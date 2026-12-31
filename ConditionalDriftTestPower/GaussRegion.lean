/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Wiener
public import ConditionalDriftTestPower.StepDensity
public import ConditionalDriftTestPower.CurveMetric
public import ConditionalDriftTestPower.Functional

/-!
# The set of Gaussian power curves
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {ρ : ℝ}

theorem GaussianPaths.IsPastCylinder.measurable {t : ℝ} (ht : t ≤ 1) {g : S.Ω → ℝ} (hg : S.IsPastCylinder lam t g) :
    Measurable[S.pathSigma lam] g := by
  obtain ⟨N, a, j, s, F, hs, h⟩ := hg
  rw [show g = fun ω => F fun i => S.path lam (a i) (j i) (s i) ω from funext h]
  have h1 : Measurable[S.pathSigma lam] fun ω => fun i => S.path lam (a i) (j i) (s i) ω :=
    @measurable_pi_iff _ _ _ (S.pathSigma lam) _ _ |>.2 fun i =>
      measurable_path_pathSigma S lam (a i) (j i) ⟨(hs i).1, (hs i).2.trans ht⟩
  exact F.continuous.measurable.comp h1

theorem SimpleField.time_mem (u : SimpleField S lam) (i : Fin (u.size + 1)) :
    u.time i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨u.time_zero ▸ u.time_strictMono.monotone (Fin.zero_le i),
    u.time_last ▸ u.time_strictMono.monotone (Fin.le_last i)⟩

theorem SimpleField.measurable_integral (u : SimpleField S lam) (a : Score) :
    Measurable[S.pathSigma lam] (u.integral a) := by
  unfold SimpleField.integral
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact ((u.coeff_past i j).measurable (u.time_mem _).2).mul
    ((measurable_path_pathSigma S lam a j (u.time_mem _)).sub
      (measurable_path_pathSigma S lam a j (u.time_mem _)))

theorem SimpleField.measurable_energy (u : SimpleField S lam) :
    Measurable[S.pathSigma lam] u.energy := by
  unfold SimpleField.energy
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact (((u.coeff_past i j).measurable (u.time_mem _).2).pow_const 2).mul_const _

theorem measurable_nullDensity (u w : SimpleField S lam) :
    Measurable[S.pathSigma lam] (nullDensity u w) := by
  unfold nullDensity
  exact Real.measurable_exp.comp (((u.measurable_integral _).add (w.measurable_integral _)).sub
    ((u.measurable_energy.add w.measurable_energy).div_const 2))

theorem nullDensity_nonneg (u w : SimpleField S lam) (ω : S.Ω) : 0 ≤ nullDensity u w ω :=
  (Real.exp_pos _).le

theorem altDensity_nonneg (ρ : ℝ) (τ : ℝ≥0) (ω : S.Ω) : 0 ≤ S.altDensity lam ρ τ ω :=
  (Real.exp_pos _).le

theorem aestronglyMeasurable_altDensity (ρ : ℝ) (τ : ℝ≥0) :
    AEStronglyMeasurable[S.pathSigma lam] (S.altDensity lam ρ τ) S.P := by
  refine AEStronglyMeasurable.congr ?_ (altDensity_ae ρ τ).symm
  exact Real.continuous_exp.comp_aestronglyMeasurable
    ((aestronglyMeasurable_wint _).sub aestronglyMeasurable_const)

/-- Prescribed integrals are those of a test of the paths, if every finite combination of them is
at most the mean positive part of the same combination of the integrands. -/
theorem exists_pathTest_of_moments {C : Type*} (ψ : C → S.Ω → ℝ) (hψ : ∀ c, MemLp (ψ c) 2 S.P)
    (hm : ∀ c, AEStronglyMeasurable[S.pathSigma lam] (ψ c) S.P) (ℓ : C → ℝ)
    (H : ∀ a : C →₀ ℝ, (a.sum fun c t => t * ℓ c) ≤
      ∫ ω, max (a.sum fun c t => t * ψ c ω) 0 ∂S.P) :
    ∃ f : S.Ω → ℝ, Measurable[S.pathSigma lam] f ∧ (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) ∧
      ∀ c, ∫ ω, f ω * ψ c ω ∂S.P = ℓ c := by
  have hint : ∀ g : Lp ℝ 2 S.P, Integrable g S.P := fun g => (Lp.memLp g).integrable one_le_two
  obtain ⟨g, hg, hN⟩ := exists_linear_of_le (fun c => (hψ c).toLp (ψ c)) ℓ
    (fun h : Lp ℝ 2 S.P => ∫ ω, max (h ω) 0 ∂S.P)
    (fun c hc x => by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c x] with ω hω
      rw [hω, Pi.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ hc.le, mul_zero])
    (fun x y => by
      rw [← integral_add (hint x).pos_part (hint y).pos_part]
      refine integral_mono_ae (hint (x + y)).pos_part ((hint x).pos_part.add (hint y).pos_part) ?_
      filter_upwards [Lp.coeFn_add x y] with ω hω
      rw [hω, Pi.add_apply]
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _)))
    (fun a => by
      have e : (Finsupp.linearCombination ℝ (fun c => (hψ c).toLp (ψ c)) a : Lp ℝ 2 S.P)
          =ᵐ[S.P] fun ω => a.sum fun c t => t * ψ c ω := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        refine (Lp.coeFn_finsetSum _ _).trans ?_
        have : ∀ c ∈ a.support, ∀ᵐ ω ∂S.P, (a c • (hψ c).toLp (ψ c) : Lp ℝ 2 S.P) ω = a c * ψ c ω :=
          fun c _ => by
            filter_upwards [Lp.coeFn_smul (a c) ((hψ c).toLp (ψ c)), (hψ c).coeFn_toLp] with ω h1 h2
            rw [h1, Pi.smul_apply, h2, smul_eq_mul]
        filter_upwards [(Finset.eventually_all a.support).2 this] with ω hω
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl hω
      rw [integral_congr_ae (e.mono fun ω hω => by rw [hω]), Finsupp.linearCombination_apply]
      exact H a)
  obtain ⟨f, hf, h01, h⟩ := exists_test_of_functional (P := S.P) g hN
  obtain ⟨f', hf', h01', -, h'⟩ := exists_conditioned_test (P := S.P) (pathSigma_le S lam)
    hf.aestronglyMeasurable (ae_of_all _ h01)
  refine ⟨f', hf', h01', fun c => ?_⟩
  rw [h' _ (hm c) ((hψ c).integrable one_le_two), ← hg c, h]
  refine integral_congr_ae ?_
  filter_upwards [(hψ c).coeFn_toLp] with ω hω
  rw [hω]

theorem integrable_test_mul {f ψ : S.Ω → ℝ} (hf : AEStronglyMeasurable f S.P)
    (h01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (hψ : Integrable ψ S.P) :
    Integrable (fun ω => f ω * ψ ω) S.P :=
  hψ.bdd_mul (c := 1) hf (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 ω).1]; exact (h01 ω).2)

theorem integral_altDensity_sub_sq (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (s t : ℝ≥0) :
    ∫ ω, (S.altDensity lam ρ s ω - S.altDensity lam ρ t ω) ^ 2 ∂S.P =
      Real.exp (s * s) - 2 * Real.exp (s * t) + Real.exp (t * t) := by
  have hi : ∀ a b : ℝ≥0, Integrable (fun ω => S.altDensity lam ρ a ω * S.altDensity lam ρ b ω) S.P :=
    fun a b => (memLp_altDensity ρ a).integrable_mul (memLp_altDensity ρ b)
  rw [show (fun ω => (S.altDensity lam ρ s ω - S.altDensity lam ρ t ω) ^ 2) = fun ω =>
    S.altDensity lam ρ s ω * S.altDensity lam ρ s ω -
      2 * (S.altDensity lam ρ s ω * S.altDensity lam ρ t ω) +
      S.altDensity lam ρ t ω * S.altDensity lam ρ t ω from funext fun ω => by ring]
  refine (integral_add ((hi s s).sub ((hi s t).const_mul 2)) (hi t t)).trans ?_
  rw [integral_sub' (hi s s) ((hi s t).const_mul 2), integral_const_mul,
    integral_altDensity_mul hρ, integral_altDensity_mul hρ, integral_altDensity_mul hρ]

/-- The densities of the alternatives depend continuously on the strength, in mean. -/
theorem tendsto_integral_altDensity_sub (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {ι : Type*}
    {l : Filter ι} {t : ι → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t l (𝓝 τ)) :
    Tendsto (fun i => ∫ ω, |S.altDensity lam ρ (t i) ω - S.altDensity lam ρ τ ω| ∂S.P) l (𝓝 0) := by
  have h1 : Tendsto (fun i => √(Real.exp ((t i : ℝ) * t i) - 2 * Real.exp ((t i : ℝ) * τ) +
      Real.exp ((τ : ℝ) * τ))) l (𝓝 0) := by
    have hc : Continuous fun s : ℝ≥0 => √(Real.exp ((s : ℝ) * s) - 2 * Real.exp ((s : ℝ) * τ) +
      Real.exp ((τ : ℝ) * τ)) := by fun_prop
    have := (hc.tendsto τ).comp ht
    simpa [Function.comp_def, show Real.exp ((τ : ℝ) * τ) - 2 * Real.exp ((τ : ℝ) * τ) + Real.exp ((τ : ℝ) * τ) = 0 by
      ring] using this
  refine squeeze_zero (fun i => integral_nonneg fun _ => abs_nonneg _) (fun i => ?_) h1
  rw [← integral_altDensity_sub_sq hρ]
  exact integral_abs_le_sqrt ((memLp_altDensity ρ (t i)).sub (memLp_altDensity ρ τ))

theorem abs_integral_test_sub_le {f : S.Ω → ℝ}
    (hf : AEStronglyMeasurable f S.P) (h01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (ρ : ℝ)
    (s t : ℝ≥0) :
    |∫ ω, f ω * S.altDensity lam ρ s ω ∂S.P - ∫ ω, f ω * S.altDensity lam ρ t ω ∂S.P| ≤
      ∫ ω, |S.altDensity lam ρ s ω - S.altDensity lam ρ t ω| ∂S.P := by
  have hi : ∀ a : ℝ≥0, Integrable (S.altDensity lam ρ a) S.P :=
    fun a => (memLp_altDensity ρ a).integrable one_le_two
  rw [← integral_sub (integrable_test_mul hf h01 (hi s)) (integrable_test_mul hf h01 (hi t))]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    ((integrable_test_mul hf h01 (hi s)).sub (integrable_test_mul hf h01 (hi t))).abs
    ((hi s).sub (hi t)).abs fun ω => ?_)
  show |f ω * _ - f ω * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (h01 ω).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (h01 ω).2

theorem GaussianPaths.IsFeasible.aestronglyMeasurable {α ζ : ℝ} {f : S.Ω → ℝ} (hf : S.IsFeasible α ζ lam f) :
    AEStronglyMeasurable f S.P :=
  (hf.1.mono (pathSigma_le S lam) le_rfl).aestronglyMeasurable

/-- Every feasible test has a power curve in the region. -/
theorem exists_mem_region (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {α ζ : ℝ} {f : S.Ω → ℝ}
    (hf : S.IsFeasible α ζ lam f) :
    ∃ p ∈ S.region α ζ lam ρ, ∀ τ, p τ = ∫ ω, f ω * S.altDensity lam ρ τ ω ∂S.P := by
  have hc : Continuous fun τ : ℝ≥0 => ∫ ω, f ω * S.altDensity lam ρ τ ω ∂S.P := by
    refine continuous_iff_continuousAt.2 fun τ => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_)
      (tendsto_integral_altDensity_sub hρ (S := S) (lam := lam) tendsto_id))
    exact abs_integral_test_sub_le hf.aestronglyMeasurable hf.2.1 ρ s τ
  exact ⟨⟨_, hc⟩, ⟨f, hf, fun _ => rfl⟩, fun _ => rfl⟩

theorem region_nonempty {α : ℝ} (hα : 0 ≤ α) (_hα1 : α ≤ 1) (ζ : ℝ) (ρ : ℝ) :
    (S.region α ζ lam ρ).Nonempty :=
  ⟨0, fun _ => 0, isFeasible_zero hα ζ, fun τ => by simp⟩

theorem region_subset (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (α ζ : ℝ) :
    S.region α ζ lam ρ ⊆ curveSpace := by
  rintro p ⟨f, hf, h⟩ τ
  have hi := (memLp_altDensity (S := S) (lam := lam) ρ τ).integrable one_le_two
  rw [h τ]
  refine ⟨integral_nonneg fun ω => mul_nonneg (hf.2.1 ω).1 (altDensity_nonneg ρ τ ω), ?_⟩
  rw [← integral_altDensity (S := S) (lam := lam) hρ τ]
  exact integral_mono (integrable_test_mul hf.aestronglyMeasurable hf.2.1 hi) hi fun ω =>
    mul_le_of_le_one_left (altDensity_nonneg ρ τ ω) (hf.2.1 ω).2

/-- The densities that define feasibility and power, indexed together. -/
noncomputable def momentFun (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (ρ : ℝ) :
    (SimpleField S lam × SimpleField S lam) ⊕ ℝ≥0 → S.Ω → ℝ
  | .inl z => nullDensity z.1 z.2
  | .inr τ => S.altDensity lam ρ τ

/-- Limits of integrals of tests give a member of the region. -/
theorem exists_region_of_moments (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {α ζ : ℝ}
    (ℓ : (SimpleField S lam × SimpleField S lam) ⊕ ℝ≥0 → ℝ)
    (H : ∀ a : ((SimpleField S lam × SimpleField S lam) ⊕ ℝ≥0) →₀ ℝ,
      (a.sum fun c t => t * ℓ c) ≤ ∫ ω, max (a.sum fun c t => t * momentFun S lam ρ c ω) 0 ∂S.P)
    (hnull : ∀ u w : SimpleField S lam, u.IsBounded ζ → ℓ (.inl (u, w)) ≤ α) :
    ∃ p ∈ S.region α ζ lam ρ, ∀ τ, p τ = ℓ (.inr τ) := by
  obtain ⟨f, hf, h01, h⟩ := exists_pathTest_of_moments (S := S) (lam := lam) (momentFun S lam ρ)
    (fun c => match c with
      | .inl z => memLp_nullDensity z.1 z.2
      | .inr τ => memLp_altDensity ρ τ)
    (fun c => match c with
      | .inl z => (measurable_nullDensity z.1 z.2).aestronglyMeasurable
      | .inr τ => aestronglyMeasurable_altDensity ρ τ) ℓ H
  obtain ⟨p, hp, hp'⟩ := exists_mem_region hρ (α := α) (ζ := ζ) (f := f)
    ⟨hf, h01, fun u w hu => (h (.inl (u, w))).trans_le (hnull u w hu)⟩
  exact ⟨p, hp, fun τ => (hp' τ).trans (h (.inr τ))⟩

theorem memLp_momentFun (ρ : ℝ)
    (c : (SimpleField S lam × SimpleField S lam) ⊕ ℝ≥0) : MemLp (momentFun S lam ρ c) 2 S.P :=
  match c with
  | .inl z => memLp_nullDensity z.1 z.2
  | .inr τ => memLp_altDensity ρ τ

theorem integral_momentFun (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (c : (SimpleField S lam × SimpleField S lam) ⊕ ℝ≥0) : ∫ ω, momentFun S lam ρ c ω ∂S.P = 1 :=
  match c with
  | .inl z => integral_nullDensity z.1 z.2
  | .inr τ => integral_altDensity hρ τ

theorem momentFun_nonneg (ρ : ℝ) (c : (SimpleField S lam × SimpleField S lam) ⊕ ℝ≥0)
    (ω : S.Ω) : 0 ≤ momentFun S lam ρ c ω :=
  match c with
  | .inl z => nullDensity_nonneg z.1 z.2 ω
  | .inr τ => altDensity_nonneg ρ τ ω

theorem isCompact_region (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (α ζ : ℝ) :
    IsCompact (S.region α ζ lam ρ) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro U hU
  have hU' : ∀ᶠ p in (U : Filter C(ℝ≥0, ℝ)), p ∈ S.region α ζ lam ρ := le_principal_iff.1 hU
  classical
  let F : C(ℝ≥0, ℝ) → S.Ω → ℝ := fun p =>
    if h : p ∈ S.region α ζ lam ρ then h.choose else fun _ => 0
  have hF : ∀ p ∈ S.region α ζ lam ρ, S.IsFeasible α ζ lam (F p) ∧
      ∀ τ, p τ = ∫ ω, F p ω * S.altDensity lam ρ τ ω ∂S.P := fun p hp => by
    simp only [F, hp, dite_true]; exact hp.choose_spec
  have hint : ∀ p ∈ S.region α ζ lam ρ, ∀ c, Integrable (fun ω => F p ω * momentFun S lam ρ c ω) S.P :=
    fun p hp c => integrable_test_mul (hF p hp).1.aestronglyMeasurable (hF p hp).1.2.1
      ((memLp_momentFun ρ c).integrable one_le_two)
  have hlim : ∀ c, ∃ y, Tendsto (fun p => ∫ ω, F p ω * momentFun S lam ρ c ω ∂S.P) U (𝓝 y) :=
    fun c => exists_ultrafilter_limit U (C := 1) (hU'.mono fun p hp => by
      rw [abs_of_nonneg (integral_nonneg fun ω => mul_nonneg ((hF p hp).1.2.1 ω).1
        (momentFun_nonneg ρ c ω)), ← integral_momentFun (S := S) (lam := lam) hρ c]
      exact integral_mono (hint p hp c) ((memLp_momentFun ρ c).integrable one_le_two) fun ω =>
        mul_le_of_le_one_left (momentFun_nonneg ρ c ω) ((hF p hp).1.2.1 ω).2)
  choose ℓ hℓ using hlim
  obtain ⟨q, hq, hq'⟩ := exists_region_of_moments (α := α) (ζ := ζ) hρ ℓ (fun a => by
    have h1 : Tendsto (fun p => a.sum fun c t => t * ∫ ω, F p ω * momentFun S lam ρ c ω ∂S.P) U
        (𝓝 (a.sum fun c t => t * ℓ c)) :=
      tendsto_finsetSum _ fun c _ => (hℓ c).const_mul _
    refine le_of_tendsto h1 (hU'.mono fun p hp => ?_)
    have hsum : Integrable (fun ω => a.sum fun c t => t * momentFun S lam ρ c ω) S.P :=
      integrable_finsetSum _ fun c _ => ((memLp_momentFun ρ c).integrable one_le_two).const_mul _
    have e : (a.sum fun c t => t * ∫ ω, F p ω * momentFun S lam ρ c ω ∂S.P) =
        ∫ ω, F p ω * (a.sum fun c t => t * momentFun S lam ρ c ω) ∂S.P := by
      simp only [Finsupp.sum, Finset.mul_sum]
      rw [integral_finsetSum _ fun c _ => by
        simpa only [mul_left_comm] using (hint p hp c).const_mul (a c)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω => by ring)
    rw [e]
    refine integral_mono (integrable_test_mul (hF p hp).1.aestronglyMeasurable (hF p hp).1.2.1 hsum)
      hsum.pos_part fun ω => ?_
    have h01 := (hF p hp).1.2.1 ω
    rcases le_total 0 (a.sum fun c t => t * momentFun S lam ρ c ω) with h | h
    · exact (mul_le_of_le_one_left h h01.2).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos h01.1 h).trans (le_max_right _ _))
    (fun u w hu => le_of_tendsto (hℓ (.inl (u, w))) (hU'.mono fun p hp => (hF p hp).1.2.2 u w hu))
  refine ⟨q, hq, ?_⟩
  have := tendsto_curve_of_continuous U (p := id) (q := q) fun t τ ht => by
    have h1 : Tendsto (fun p : C(ℝ≥0, ℝ) => ∫ ω, F p ω * S.altDensity lam ρ τ ω ∂S.P) U (𝓝 (q τ)) := by
      rw [hq' τ]; exact hℓ (.inr τ)
    have h2 : Tendsto (fun p : C(ℝ≥0, ℝ) => p (t p) - ∫ ω, F p ω * S.altDensity lam ρ τ ω ∂S.P) U
        (𝓝 0) := by
      refine squeeze_zero_norm' (hU'.mono fun p hp => ?_)
        (tendsto_integral_altDensity_sub (S := S) (lam := lam) hρ ht)
      rw [(hF p hp).2 (t p)]
      exact abs_integral_test_sub_le (hF p hp).1.aestronglyMeasurable (hF p hp).1.2.1 ρ _ _
    simpa using h2.add h1
  exact this

theorem isFeasible_combo {α ζ : ℝ} {ι : Type*} (s : Finset ι) (w b : ι → ℝ) (f : ι → S.Ω → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hb : ∑ i ∈ s, w i * b i ≤ α)
    (hf : ∀ i ∈ s, S.IsFeasible (b i) ζ lam (f i)) :
    S.IsFeasible α ζ lam fun ω => ∑ i ∈ s, w i * f i ω := by
  refine ⟨Finset.measurable_fun_sum _ fun i hi => (hf i hi).1.const_mul _, fun ω => ⟨?_, ?_⟩, ?_⟩
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) ((hf i hi).2.1 ω).1
  · rw [← hw1]
    exact Finset.sum_le_sum fun i hi => mul_le_of_le_one_right (hw i hi) ((hf i hi).2.1 ω).2
  · intro u v hu
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left ((hf i hi).2.2 u v hu) (hw i hi)).trans hb)
    simp only [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i hi => (integrable_test_mul (hf i hi).aestronglyMeasurable
      (hf i hi).2.1 ((memLp_nullDensity u v).integrable one_le_two)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem convex_region (α ζ : ℝ) (ρ : ℝ) : Convex ℝ (S.region α ζ lam ρ) := by
  rintro p ⟨f, hf, hp⟩ q ⟨g, hg, hq⟩ a b ha hb hab
  refine ⟨fun ω => ∑ i : Bool, (cond i a b) * (cond i f g) ω, isFeasible_combo Finset.univ
    (fun i => cond i a b) (fun _ => α) (fun i => cond i f g) (by simp [ha, hb]) (by simp [hab])
    (by simp [← add_mul, hab]) (by simp [hf, hg]), fun τ => ?_⟩
  have hi := (memLp_altDensity (S := S) (lam := lam) ρ τ).integrable one_le_two
  have e : ∀ ω, (∑ i : Bool, (cond i a b) * (cond i f g) ω) * S.altDensity lam ρ τ ω =
      a * (f ω * S.altDensity lam ρ τ ω) + b * (g ω * S.altDensity lam ρ τ ω) := fun ω => by
    simp; ring
  simp only [e]
  refine Eq.symm ((integral_add ((integrable_test_mul hf.aestronglyMeasurable hf.2.1 hi).const_mul _)
    ((integrable_test_mul hg.aestronglyMeasurable hg.2.1 hi).const_mul _)).trans ?_)
  rw [integral_const_mul, integral_const_mul, ← hp τ, ← hq τ]
  simp

/-- A test with values in `[0, 1]` almost surely, equal almost surely to a function of the paths,
and of size at most `α` under every simple null density is equal almost surely to a feasible test.
-/
theorem exists_feasible_of_ae {α ζ : ℝ} {f : S.Ω → ℝ}
    (hf : AEStronglyMeasurable[S.pathSigma lam] f S.P) (h01 : ∀ᵐ ω ∂S.P, 0 ≤ f ω ∧ f ω ≤ 1)
    (h : ∀ u w : SimpleField S lam, u.IsBounded ζ → ∫ ω, f ω * nullDensity u w ω ∂S.P ≤ α) :
    ∃ f' : S.Ω → ℝ, S.IsFeasible α ζ lam f' ∧ f' =ᵐ[S.P] f := by
  obtain ⟨f', hf', h01', he, h'⟩ := exists_conditioned_test (P := S.P) (pathSigma_le S lam)
    (hf.mono (pathSigma_le S lam)) h01
  exact ⟨f', ⟨hf', h01', fun u w hu => (h' _ (measurable_nullDensity u w).aestronglyMeasurable
    ((memLp_nullDensity u w).integrable one_le_two)).trans_le (h u w hu)⟩, he hf⟩

end ConditionalDriftTestPower
