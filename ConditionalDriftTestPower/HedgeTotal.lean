/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Trigonometric functions of a family of variables are total

Let `g` be integrable and orthogonal to every cosine, with every phase, of a finite linear
combination of a family of measurable real variables. Then `∫ g H = 0` for every function `H` that
is measurable in the family and for which `g H` is integrable.
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω I : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem map_restrict_eq {X : I → Ω → ℝ} (hX : ∀ i, Measurable (X i)) {μ ρ : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (h : ∀ (T : Finset I) (θ : T → ℝ),
      ∫ ω, Complex.exp ((∑ i, θ i * X i ω : ℝ) * Complex.I) ∂μ =
        ∫ ω, Complex.exp ((∑ i, θ i * X i ω : ℝ) * Complex.I) ∂ρ) :
    μ.map (fun ω i => X i ω) = ρ.map (fun ω i => X i ω) := by
  classical
  have hΦ : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX
  have h1 : IsProjectiveLimit (μ.map fun ω i => X i ω)
      fun T : Finset I => (ρ.map fun ω i => X i ω).map T.restrict := by
    intro T
    have hT : Measurable (T.restrict : (I → ℝ) → T → ℝ) := by fun_prop
    show (μ.map fun ω i => X i ω).map T.restrict = (ρ.map fun ω i => X i ω).map T.restrict
    rw [Measure.map_map hT hΦ, Measure.map_map hT hΦ]
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_apply, charFunDual_apply, integral_map (hT.comp hΦ).aemeasurable (by fun_prop),
      integral_map (hT.comp hΦ).aemeasurable (by fun_prop)]
    have e : ∀ ω, L ((T.restrict ∘ fun ω i => X i ω) ω) =
        ∑ i : T, L (Pi.single i 1) * X i ω := fun ω => by
      have h2 : (T.restrict ∘ fun ω i => X i ω) ω =
          ∑ i : T, X i ω • (Pi.single i (1 : ℝ) : T → ℝ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [h2, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    simp only [e]
    exact h T fun i => L (Pi.single i 1)
  exact h1.unique fun T => rfl

/-- If an integrable `g` is orthogonal to all cosines, with every phase `φ`, of finite linear
combinations of the measurable variables `X i`, then `∫ g H = 0` for every function `H` that is
measurable in these variables and for which `g H` is integrable. -/
theorem integral_eq_zero_of_trig {X : I → Ω → ℝ} (hX : ∀ i, Measurable (X i)) {g : Ω → ℝ}
    (hg : Integrable g P)
    (h : ∀ (T : Finset I) (θ : I → ℝ) (φ : ℝ),
      ∫ ω, g ω * Real.cos (∑ i ∈ T, θ i * X i ω + φ) ∂P = 0)
    {H : Ω → ℝ} (hH : Measurable[MeasurableSpace.comap (fun ω i => X i ω) inferInstance] H)
    (hi : Integrable (fun ω => g ω * H ω) P) : ∫ ω, g ω * H ω ∂P = 0 := by
  classical
  have hΦ : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX
  let μ := P.withDensity fun ω => ENNReal.ofReal (g ω)
  let ρ := P.withDensity fun ω => ENNReal.ofReal (-g ω)
  have m1 : AEMeasurable (fun ω => ENNReal.ofReal (g ω)) P := hg.1.aemeasurable.ennreal_ofReal
  have m2 : AEMeasurable (fun ω => ENNReal.ofReal (-g ω)) P := hg.1.aemeasurable.neg.ennreal_ofReal
  have f1 : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hg.2
  have f2 : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have split : ∀ x : ℝ, (ENNReal.ofReal x).toReal - (ENNReal.ofReal (-x)).toReal = x := fun x => by
    rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]
  have p1 : Integrable (fun ω => (ENNReal.ofReal (g ω)).toReal) P := by
    simpa only [ENNReal.toReal_ofReal'] using hg.pos_part
  have p2 : Integrable (fun ω => (ENNReal.ofReal (-g ω)).toReal) P := by
    simpa only [ENNReal.toReal_ofReal'] using hg.neg_part
  have key : μ.map (fun ω i => X i ω) = ρ.map (fun ω i => X i ω) := by
    refine map_restrict_eq hX fun T θ => ?_
    set Y : Ω → ℝ := fun ω => ∑ i, θ i * X i ω with hY
    have hYm : Measurable Y := by fun_prop
    have hb : ∀ᵐ ω ∂P, ‖Complex.exp ((Y ω : ℝ) * Complex.I)‖ ≤ 1 :=
      ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le
    have hEm : AEStronglyMeasurable (fun ω => Complex.exp ((Y ω : ℝ) * Complex.I)) P := by fun_prop
    rw [integral_withDensity_eq_integral_toReal_smul₀ m1 (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ m2 (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← sub_eq_zero]
    have s1 : Integrable (fun ω => (ENNReal.ofReal (g ω)).toReal •
        Complex.exp ((Y ω : ℝ) * Complex.I)) P := p1.smul_bdd 1 hEm hb
    have s2 : Integrable (fun ω => (ENNReal.ofReal (-g ω)).toReal •
        Complex.exp ((Y ω : ℝ) * Complex.I)) P := p2.smul_bdd 1 hEm hb
    change ∫ ω, (ENNReal.ofReal (g ω)).toReal • Complex.exp ((Y ω : ℝ) * Complex.I) ∂P -
      ∫ ω, (ENNReal.ofReal (-g ω)).toReal • Complex.exp ((Y ω : ℝ) * Complex.I) ∂P = 0
    rw [← integral_sub s1 s2]
    simp only [← sub_smul, split]
    have hint : Integrable (fun ω => g ω • Complex.exp ((Y ω : ℝ) * Complex.I)) P :=
      hg.smul_bdd 1 hEm hb
    have hθ : ∀ ω, Y ω = ∑ i ∈ T, (fun i => if hi : i ∈ T then θ ⟨i, hi⟩ else 0) i * X i ω :=
      fun ω => by
        rw [← Finset.sum_coe_sort T]
        simp [hY]
    refine Complex.ext ?_ ?_
    · rw [← RCLike.re_eq_complex_re, ← integral_re hint]
      have := h T (fun i => if hi : i ∈ T then θ ⟨i, hi⟩ else 0) 0
      simp only [← hθ, add_zero] at this
      simpa [Complex.exp_ofReal_mul_I_re] using this
    · rw [← RCLike.im_eq_complex_im, ← integral_im hint]
      have := h T (fun i => if hi : i ∈ T then θ ⟨i, hi⟩ else 0) (-(Real.pi / 2))
      simp only [← hθ, ← sub_eq_add_neg, Real.cos_sub_pi_div_two] at this
      simpa [Complex.exp_ofReal_mul_I_im] using this
  obtain ⟨H', hH', rfl⟩ := hH.exists_eq_measurable_comp
  have e : ∫ ω, (H' ∘ fun ω i => X i ω) ω ∂μ = ∫ ω, (H' ∘ fun ω i => X i ω) ω ∂ρ := by
    simp only [Function.comp]
    rw [← integral_map (φ := fun ω i => X i ω) hΦ.aemeasurable hH'.aestronglyMeasurable,
      ← integral_map (φ := fun ω i => X i ω) hΦ.aemeasurable hH'.aestronglyMeasurable, key]
  rw [integral_withDensity_eq_integral_toReal_smul₀ m1 (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ m2 (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at e
  have hHm : AEStronglyMeasurable (H' ∘ fun ω i => X i ω) P := (hH'.comp hΦ).aestronglyMeasurable
  have q1 : Integrable (fun ω => (ENNReal.ofReal (g ω)).toReal • (H' ∘ fun ω i => X i ω) ω) P := by
    refine hi.norm.mono' (p1.1.smul hHm) (ae_of_all _ fun ω => ?_)
    rw [norm_smul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [ENNReal.toReal_ofReal', Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have q2 : Integrable (fun ω => (ENNReal.ofReal (-g ω)).toReal • (H' ∘ fun ω i => X i ω) ω) P := by
    refine hi.norm.mono' (p2.1.smul hHm) (ae_of_all _ fun ω => ?_)
    rw [norm_smul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [ENNReal.toReal_ofReal', Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  rw [← sub_eq_zero, ← integral_sub q1 q2] at e
  simpa only [smul_eq_mul, ← sub_mul, split] using e

/-- In `L²` a function is approximated by a linear space `V` of functions if it is orthogonal to
everything that is orthogonal to `V`. -/
theorem approx_of_orth (V : Submodule ℝ (Ω → ℝ)) (hV : ∀ f ∈ V, MemLp f 2 P) {h : Ω → ℝ}
    (hh : MemLp h 2 P)
    (H : ∀ g : Ω → ℝ, MemLp g 2 P → (∀ f ∈ V, ∫ ω, g ω * f ω ∂P = 0) → ∫ ω, g ω * h ω ∂P = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ f ∈ V, ∫ ω, (h ω - f ω) ^ 2 ∂P ≤ ε := by
  have inner_eq : ∀ a b : Lp ℝ 2 P, ⟪a, b⟫ = ∫ ω, a ω * b ω ∂P := fun a b => by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [mul_comm])
  let W : Submodule ℝ (Lp ℝ 2 P) :=
    { carrier := {a | ∃ f ∈ V, a =ᵐ[P] f}
      add_mem' := by
        rintro a b ⟨f, hf, h1⟩ ⟨g, hg, h2⟩
        exact ⟨f + g, V.add_mem hf hg, (Lp.coeFn_add a b).trans (h1.add h2)⟩
      zero_mem' := ⟨0, V.zero_mem, Lp.coeFn_zero _ _ _⟩
      smul_mem' := by
        rintro c a ⟨f, hf, h1⟩
        exact ⟨c • f, V.smul_mem c hf, (Lp.coeFn_smul c a).trans (h1.const_smul c)⟩ }
  have hmem : hh.toLp h ∈ closure (W : Set (Lp ℝ 2 P)) := by
    rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
    refine (Submodule.mem_orthogonal _ _).2 fun g hg => ?_
    rw [inner_eq]
    have h1 := H g (Lp.memLp g) fun f hf => by
      have h2 := (Submodule.mem_orthogonal' _ _).1 hg ((hV f hf).toLp f) ⟨f, hf, (hV f hf).coeFn_toLp⟩
      rw [inner_eq] at h2
      rw [← h2]
      refine integral_congr_ae ?_
      filter_upwards [(hV f hf).coeFn_toLp] with ω hω
      rw [hω]
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with ω hω
    rw [hω]
  obtain ⟨a, ⟨f, hf, haf⟩, hd⟩ := Metric.mem_closure_iff.1 hmem √ε (Real.sqrt_pos.2 hε)
  refine ⟨f, hf, ?_⟩
  have h1 : ∫ ω, (h ω - f ω) ^ 2 ∂P = ‖hh.toLp h - a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, haf, Lp.coeFn_sub (hh.toLp h) a] with ω h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2, sq]
  rw [h1, ← dist_eq_norm]
  calc dist (hh.toLp h) a ^ 2 ≤ √ε ^ 2 := pow_le_pow_left₀ dist_nonneg hd.le 2
    _ = ε := Real.sq_sqrt hε.le

theorem int_mul {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P) :
    Integrable (fun ω => a ω * b ω) P := ha.integrable_mul hb

/-- The Cauchy–Schwarz inequality for two square-integrable functions. -/
theorem integral_mul_sq_le {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P) :
    (∫ ω, a ω * b ω ∂P) ^ 2 ≤ (∫ ω, a ω ^ 2 ∂P) * ∫ ω, b ω ^ 2 ∂P := by
  have key : ∀ {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P),
      ⟪hf.toLp f, hg.toLp g⟫ = ∫ ω, f ω * g ω ∂P := fun hf hg => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
    rw [h1, h2]
    simp [mul_comm]
  have := real_inner_mul_inner_self_le (ha.toLp a) (hb.toLp b)
  rw [key, key, key] at this
  simpa only [sq] using this

end Hedge

end ConditionalDriftTestPower
