/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.GaussianBasics
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Tests from linear functionals
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- Hahn–Banach for prescribed values: if every finite combination of the prescribed values is at
most the sublinear function `N` of the same combination of the vectors, then a linear functional
below `N` takes the prescribed values. -/
theorem exists_linear_of_le {E C : Type*} [AddCommGroup E] [Module ℝ E] (v : C → E) (ℓ : C → ℝ)
    (N : E → ℝ) (N_hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (N_add : ∀ x y, N (x + y) ≤ N x + N y)
    (H : ∀ a : C →₀ ℝ, Finsupp.linearCombination ℝ ℓ a ≤ N (Finsupp.linearCombination ℝ v a)) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ c, g (v c) = ℓ c) ∧ ∀ x, g x ≤ N x := by
  set A := Finsupp.linearCombination ℝ v
  set B := Finsupp.linearCombination ℝ ℓ
  have N0 : N 0 = 0 := by
    have h := N_hom 2 two_pos 0
    rw [smul_zero] at h; linarith
  have hker : LinearMap.ker A ≤ LinearMap.ker B := fun a ha => by
    rw [LinearMap.mem_ker] at ha ⊢
    refine le_antisymm ?_ ?_
    · have := H a; rwa [ha, N0] at this
    · have := H (-a); rw [map_neg, map_neg, ha, neg_zero, N0] at this; linarith
  let f : E →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range A, (Submodule.liftQ _ B hker).comp A.quotKerEquivRange.symm.toLinearMap⟩
  have hf : ∀ a : C →₀ ℝ, ∀ h : A a ∈ LinearMap.range A, f ⟨A a, h⟩ = B a := fun a h => by
    change (Submodule.liftQ _ B hker) (A.quotKerEquivRange.symm ⟨A a, h⟩) = B a
    rw [LinearMap.quotKerEquivRange_symm_apply_image A a h, Submodule.mkQ_apply,
      Submodule.liftQ_apply]
  obtain ⟨g, hg, hN⟩ := exists_extension_of_le_sublinear f N N_hom N_add (by
    rintro ⟨x, ⟨a, rfl⟩⟩
    exact (hf a _).trans_le (H a))
  refine ⟨g, fun c => ?_, hN⟩
  have h1 : A (Finsupp.single c 1) = v c := by simp [A]
  have h2 : g (A (Finsupp.single c 1)) = B (Finsupp.single c 1) :=
    (hg ⟨A (Finsupp.single c 1), ⟨_, rfl⟩⟩).trans (hf _ _)
  simpa [B, h1] using h2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A linear functional on `L²` that is at most `h ↦ E h₊` is integration against a function with
values in `[0, 1]`. -/
theorem exists_test_of_functional [IsProbabilityMeasure P] (Λ : Lp ℝ 2 P →ₗ[ℝ] ℝ)
    (h : ∀ g, Λ g ≤ ∫ ω, max (g ω) 0 ∂P) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) ∧ ∀ g, Λ g = ∫ ω, f ω * g ω ∂P := by
  have hint : ∀ g : Lp ℝ 2 P, Integrable g P := fun g => (Lp.memLp g).integrable one_le_two
  have hb : ∀ g : Lp ℝ 2 P, ∫ ω, max (g ω) 0 ∂P ≤ ‖g‖ := fun g => by
    calc ∫ ω, max (g ω) 0 ∂P ≤ ∫ ω, |g ω| ∂P := integral_mono (hint g).pos_part (hint g).abs
          fun ω => max_le (le_abs_self _) (abs_nonneg _)
      _ = (eLpNorm g 1 P).toReal := by
          rw [eLpNorm_one_eq_lintegral_enorm (hint g).1, ← integral_norm_eq_lintegral_enorm (hint g).1]; rfl
      _ ≤ ‖g‖ := by
          rw [Lp.norm_def]
          exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g)
            (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  have hΛ : ∀ g, ‖Λ g‖ ≤ 1 * ‖g‖ := fun g => by
    rw [one_mul, Real.norm_eq_abs, abs_le]
    refine ⟨?_, (h g).trans (hb g)⟩
    have := (h (-g)).trans (hb (-g))
    rw [map_neg, norm_neg] at this; linarith
  set L : StrongDual ℝ (Lp ℝ 2 P) := Λ.mkContinuous 1 hΛ
  set f₀ : Lp ℝ 2 P := (InnerProductSpace.toDual ℝ (Lp ℝ 2 P)).symm L
  have hf₀ : ∀ g, Λ g = ∫ ω, f₀ ω * g ω ∂P := fun g => by
    have h1 : inner ℝ f₀ g = Λ g := InnerProductSpace.toDual_symm_apply
    rw [← h1, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [mul_comm])
  have hset : ∀ (c : ℝ) (A : Set Ω) (hA : MeasurableSet A),
      c * ∫ ω in A, f₀ ω ∂P ≤ max c 0 * P.real A := fun c A hA => by
    have hm : MemLp (A.indicator fun _ => c) 2 P := (memLp_const c).indicator hA.nullMeasurableSet
    have h1 := h (hm.toLp _)
    rw [hf₀, integral_congr_ae (g := fun ω => A.indicator (fun ω => c * f₀ ω) ω),
      integral_indicator hA, integral_const_mul] at h1
    · refine h1.trans (le_of_eq ?_)
      rw [integral_congr_ae (g := A.indicator fun _ => max c 0), integral_indicator hA,
        setIntegral_const, smul_eq_mul, mul_comm]
      filter_upwards [hm.coeFn_toLp] with ω hω
      rw [hω]; by_cases hh : ω ∈ A <;> simp [hh]
    · filter_upwards [hm.coeFn_toLp] with ω hω
      rw [hω]; by_cases hh : ω ∈ A <;> simp [hh, mul_comm]
  have h0 : 0 ≤ᵐ[P] f₀ := ae_nonneg_of_forall_setIntegral_nonneg (hint f₀) fun A hA _ => by
    have := hset (-1) A hA; simp at this; exact this
  have h1 : 0 ≤ᵐ[P] fun ω => 1 - f₀ ω :=
    ae_nonneg_of_forall_setIntegral_nonneg ((integrable_const 1).sub (hint f₀)) fun A hA _ => by
      have := hset 1 A hA
      rw [integral_sub (integrable_const 1).integrableOn (hint f₀).integrableOn]
      simp at this ⊢; exact this
  have hm := (Lp.stronglyMeasurable f₀).measurable
  refine ⟨fun ω => max 0 (min (f₀ ω) 1), measurable_const.max (hm.min measurable_const),
    fun ω => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, fun g => ?_⟩
  rw [hf₀]
  refine integral_congr_ae ?_
  filter_upwards [h0, h1] with ω a b
  simp only [Pi.zero_apply] at a b
  rw [min_eq_left (by linarith), max_eq_right a]

/-- Conditioning a test on a sub-sigma-algebra keeps its integrals against the integrable functions
that are almost everywhere strongly measurable for this sub-sigma-algebra. -/
theorem exists_conditioned_test [IsProbabilityMeasure P] {m₀ : MeasurableSpace Ω} (hm : m₀ ≤ mΩ)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable[mΩ] f P) (h01 : ∀ᵐ ω ∂P, 0 ≤ f ω ∧ f ω ≤ 1) :
    ∃ f' : Ω → ℝ, Measurable[m₀] f' ∧ (∀ ω, 0 ≤ f' ω ∧ f' ω ≤ 1) ∧
      (AEStronglyMeasurable[m₀] f P → f' =ᵐ[P] f) ∧
      ∀ ψ : Ω → ℝ, AEStronglyMeasurable[m₀] ψ P → Integrable ψ P →
        ∫ ω, f' ω * ψ ω ∂P = ∫ ω, f ω * ψ ω ∂P := by
  have hfi : Integrable f P := by
    refine Integrable.of_bound hf 1 ?_
    filter_upwards [h01] with ω h; rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  set f₁ := P[f | m₀]
  have hm₁ : Measurable[m₀] f₁ := stronglyMeasurable_condExp.measurable
  have h0 : ∀ᵐ ω ∂P, 0 ≤ f₁ ω := condExp_nonneg (h01.mono fun _ h => h.1)
  have h1 : ∀ᵐ ω ∂P, f₁ ω ≤ 1 := by
    have := condExp_mono (m := m₀) hfi (integrable_const (1 : ℝ)) (h01.mono fun _ h => h.2)
    rwa [condExp_const hm] at this
  have he : (fun ω => max 0 (min (f₁ ω) 1)) =ᵐ[P] f₁ := by
    filter_upwards [h0, h1] with ω a b
    rw [min_eq_left b, max_eq_right a]
  refine ⟨fun ω => max 0 (min (f₁ ω) 1), measurable_const.max (hm₁.min measurable_const),
    fun ω => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, fun h => ?_, fun ψ hψ hψi => ?_⟩
  · exact he.trans (condExp_of_aestronglyMeasurable' hm h hfi)
  · have hprod : Integrable (f * ψ) P := by
      refine (hψi.bdd_mul (c := 1) hf ?_)
      filter_upwards [h01] with ω h; rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
    have h2 := condExp_mul_of_aestronglyMeasurable_right hψ hprod hfi
    rw [← integral_condExp hm (f := fun ω => f ω * ψ ω)]
    refine integral_congr_ae ?_
    filter_upwards [he, h2] with ω a b
    rw [a]; exact b.symm

/-- Along an ultrafilter, convergence at every convergent choice of points gives convergence in
the compact-open topology. -/
theorem tendsto_curve_of_continuous {ι : Type*} (U : Ultrafilter ι) {p : ι → C(ℝ≥0, ℝ)}
    {q : C(ℝ≥0, ℝ)}
    (H : ∀ (t : ι → ℝ≥0) (τ : ℝ≥0), Tendsto t U (𝓝 τ) → Tendsto (fun i => p i (t i)) U (𝓝 (q τ))) :
    Tendsto p U (𝓝 q) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hne
  have h1 : ∀ᶠ i in (U : Filter ι), ∃ x ∈ K, ε ≤ dist (q x) (p i x) := by
    refine (Ultrafilter.eventually_not.2 hne).mono fun i hi => ?_
    push Not at hi
    exact hi
  have hK0 : K.Nonempty := by
    obtain ⟨i, x, hx, -⟩ := h1.exists
    exact ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ := hK0
  classical
  let t : ι → ℝ≥0 := fun i => if h : ∃ x ∈ K, ε ≤ dist (q x) (p i x) then h.choose else x₀
  have ht : ∀ i, t i ∈ K := fun i => by
    by_cases h : ∃ x ∈ K, ε ≤ dist (q x) (p i x)
    · simp only [t, h, dite_true]; exact h.choose_spec.1
    · simp only [t, h, dite_false]; exact hx₀
  obtain ⟨τ, -, hτ⟩ := hK.ultrafilter_le_nhds (U.map t) (by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.mem_map.2 (Filter.univ_mem' ht))
  have hτ' : Tendsto t U (𝓝 τ) := hτ
  have h2 : Tendsto (fun i => dist (q (t i)) (p i (t i))) U (𝓝 (dist (q τ) (q τ))) :=
    ((q.continuous.tendsto τ).comp hτ').dist (H t τ hτ')
  rw [dist_self] at h2
  obtain ⟨i, hi, hi'⟩ := (h1.and (h2.eventually (gt_mem_nhds hε))).exists
  have h3 : ε ≤ dist (q (t i)) (p i (t i)) := by
    simp only [t, hi, dite_true]; exact hi.choose_spec.2
  exact absurd hi' (not_lt.2 h3)

/-- A bounded real function has a limit along an ultrafilter. -/
theorem exists_ultrafilter_limit {ι : Type*} (U : Ultrafilter ι) {x : ι → ℝ} {C : ℝ}
    (h : ∀ᶠ i in (U : Filter ι), |x i| ≤ C) : ∃ y, Tendsto x U (𝓝 y) := by
  obtain ⟨y, -, hy⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (U.map x) (by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h.mono fun i hi => abs_le.1 hi)
  exact ⟨y, hy⟩

/-- On a probability space the mean absolute value is at most the root mean square. -/
theorem integral_abs_le_sqrt [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) := by
  refine Real.le_sqrt_of_sq_le ?_
  set c := ∫ ω, |f ω| ∂P
  have h1 : Integrable (fun ω => |f ω|) P := (hf.integrable one_le_two).abs
  have h2 : Integrable (fun ω => f ω ^ 2) P := hf.integrable_sq
  have h : 0 ≤ ∫ ω, (|f ω| - c) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have e : ∫ ω, (|f ω| - c) ^ 2 ∂P = ∫ ω, f ω ^ 2 ∂P - 2 * c * c + c ^ 2 := by
    rw [show (fun ω => (|f ω| - c) ^ 2) = fun ω => f ω ^ 2 - 2 * c * |f ω| + c ^ 2 from
      funext fun ω => by rw [sub_sq, sq_abs]; ring]
    refine (integral_add (h2.sub (h1.const_mul (2 * c))) (integrable_const (c ^ 2))).trans ?_
    rw [integral_sub' h2 (h1.const_mul (2 * c)), integral_const_mul]
    simp [c]
  nlinarith

/-- The Cauchy–Schwarz inequality for integrals of real functions. -/
theorem abs_integral_mul_le [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) :
    ∫ ω, |f ω * g ω| ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) * √(∫ ω, g ω ^ 2 ∂P) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (f := fun ω => |f ω|)
    (g := fun ω => |g ω|) (p := 2) (q := 2) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _)
    (by simpa using! hf.abs) (by simpa using! hg.abs)
  simp only [Real.rpow_two, sq_abs, ← abs_mul] at h
  rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

end ConditionalDriftTestPower
