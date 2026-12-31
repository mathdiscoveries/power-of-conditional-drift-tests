/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Moments.MGFAnalytic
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
# One Gaussian step independent of the past

Integrals of functions of the past and of a Gaussian vector that is independent of the past.
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace StepDensity

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### Gaussian moments -/

theorem gauss_exp (t : ℝ) (v : ℝ≥0) :
    ∫ x, Real.exp (t * x) ∂gaussianReal 0 v = Real.exp (v * t ^ 2 / 2) := by
  have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) t
  simpa [mgf] using this

theorem gauss_id_exp (v : ℝ≥0) :
    ∫ x, x * Real.exp x ∂gaussianReal 0 v = v * Real.exp (v / 2) := by
  have h1 := hasDerivAt_mgf (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (t := 1) (by simp)
  rw [mgf_fun_id_gaussianReal] at h1
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (0 * t + v * t ^ 2 / 2)) (v * Real.exp (v / 2)) 1 := by
    have h3 : HasDerivAt (fun t : ℝ => 0 * t + v * t ^ 2 / 2) (v : ℝ) 1 := by
      have h4 := (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (v : ℝ)).div_const 2)
      have h5 := ((hasDerivAt_id (1 : ℝ)).const_mul 0).add h4
      refine (h5.congr_deriv (by norm_num)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp
    convert h3.exp using 1
    norm_num
    ring
  have := h1.unique h2
  simpa using this

theorem gauss_sq (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

theorem gauss_integrable_pow (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) := by
  have h : MemLp (fun x : ℝ => x) n (gaussianReal 0 v) := memLp_id_gaussianReal' n (by simp)
  have := h.integrable_norm_pow'
  refine this.mono (by fun_prop) (ae_of_all _ fun x => ?_)
  simp

theorem gauss_integrable_id_exp (v : ℝ≥0) :
    Integrable (fun x : ℝ => x * Real.exp x) (gaussianReal 0 v) := by
  have h1 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by simp)
  have h2 : MemLp (fun x : ℝ => Real.exp x) 2 (gaussianReal 0 v) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    refine (integrable_exp_mul_gaussianReal (μ := 0) (v := v) 2).congr (ae_of_all _ fun x => ?_)
    simp only [← Real.exp_nat_mul]
    norm_num
  exact h1.integrable_mul h2

/-! ### Fubini for one step -/

variable {Ω ι : Type*}

section Fub

variable {E : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {J : Finset ι}

/-- The conditional law of a linear combination of the step. -/
noncomputable def stepKernel (q : E → ℝ≥0) (hq : Measurable q) : Kernel E ℝ :=
  ⟨fun y => gaussianReal 0 (q y),
    measurable_gaussianReal.comp (measurable_const.prodMk hq)⟩

instance (q : E → ℝ≥0) (hq : Measurable q) : IsMarkovKernel (stepKernel q hq) :=
  ⟨fun _ => instIsProbabilityMeasureGaussianReal _ _⟩

theorem map_step {Y : Ω → E} (hY : Measurable Y) {V : Ω → J → ℝ} (hV : Measurable V)
    (hind : IndepFun Y V P) {v : J → ℝ≥0}
    (law : ∀ a : J → ℝ, P.map (fun ω => ∑ z, a z * V ω z) =
      gaussianReal 0 (∑ z, a z ^ 2 * v z).toNNReal)
    {a : J → E → ℝ} (ha : ∀ z, Measurable (a z)) :
    P.map (fun ω => (Y ω, ∑ z, a z (Y ω) * V ω z)) =
      (P.map Y) ⊗ₘ stepKernel (fun y => (∑ z, a z y ^ 2 * v z).toNNReal) (by fun_prop) := by
  have hm : Measurable fun p : E × (J → ℝ) => (p.1, ∑ z, a z p.1 * p.2 z) := by fun_prop
  have h1 : P.map (fun ω => (Y ω, ∑ z, a z (Y ω) * V ω z)) =
      ((P.map Y).prod (P.map V)).map fun p : E × (J → ℝ) => (p.1, ∑ z, a z p.1 * p.2 z) := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hV.aemeasurable).1 hind,
      Measure.map_map hm (hY.prodMk hV)]
    rfl
  have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  rw [h1]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm, lintegral_prod (fun p : E × (J → ℝ) => f (p.1, ∑ z, a z p.1 * p.2 z))
    (hf.comp hm).aemeasurable, Measure.lintegral_compProd hf]
  refine lintegral_congr fun y => ?_
  have h2 : stepKernel (fun y => (∑ z, a z y ^ 2 * v z).toNNReal) (by fun_prop) y =
      (P.map V).map fun w => ∑ z, a z y * w z := by
    rw [Measure.map_map (by fun_prop) hV]
    exact (law fun z => a z y).symm
  rw [h2, lintegral_map (f := fun b => f (y, b)) (by fun_prop) (by fun_prop)]

/-- Integrate out a Gaussian vector `V` that is independent of `Y`. -/
theorem integral_mul_of_indep {Y : Ω → E} (hY : Measurable Y) {V : Ω → J → ℝ} (hV : Measurable V)
    (hind : IndepFun Y V P) {v : J → ℝ≥0}
    (law : ∀ a : J → ℝ, P.map (fun ω => ∑ z, a z * V ω z) =
      gaussianReal 0 (∑ z, a z ^ 2 * v z).toNNReal)
    {a : J → E → ℝ} (ha : ∀ z, Measurable (a z)) {H : E → ℝ} (hH : Measurable H)
    (hi : Integrable (fun ω => H (Y ω)) P) {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} {q : E → ℝ}
    (hq : ∀ y, ∑ z, a z y ^ 2 * (v z : ℝ) = q y)
    (hint : ∀ y, Integrable (fun x => φ (q y, x)) (gaussianReal 0 (q y).toNNReal))
    (hb : ∀ y, ∫ x, |φ (q y, x)| ∂gaussianReal 0 (q y).toNNReal ≤ C) :
    Integrable (fun ω => H (Y ω) * φ (q (Y ω), ∑ z, a z (Y ω) * V ω z)) P ∧
      ∫ ω, H (Y ω) * φ (q (Y ω), ∑ z, a z (Y ω) * V ω z) ∂P =
        ∫ ω, H (Y ω) * ∫ x, φ (q (Y ω), x) ∂gaussianReal 0 (q (Y ω)).toNNReal ∂P := by
  obtain rfl : (fun y => ∑ z, a z y ^ 2 * (v z : ℝ)) = q := funext hq
  have hqm : Measurable fun y => ∑ z, a z y ^ 2 * (v z : ℝ) := by fun_prop
  have key := map_step hY hV hind law ha
  have hΨ : Measurable fun p : E × ℝ => H p.1 * φ (∑ z, a z p.1 ^ 2 * (v z : ℝ), p.2) := by
    fun_prop
  have hpair : Measurable fun ω => (Y ω, ∑ z, a z (Y ω) * V ω z) := by fun_prop
  have hprob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hI : Integrable (fun p : E × ℝ => H p.1 * φ (∑ z, a z p.1 ^ 2 * (v z : ℝ), p.2))
      (P.map fun ω => (Y ω, ∑ z, a z (Y ω) * V ω z)) := by
    rw [key]
    refine (Measure.integrable_compProd_iff hΨ.aestronglyMeasurable).2
      ⟨ae_of_all _ fun y => show Integrable
        (fun x => H y * φ (∑ z, a z y ^ 2 * (v z : ℝ), x))
        (gaussianReal 0 (∑ z, a z y ^ 2 * (v z : ℝ)).toNNReal) from (hint y).const_mul _, ?_⟩
    have hm1 : StronglyMeasurable fun y => ∫ x, ‖H y * φ (∑ z, a z y ^ 2 * (v z : ℝ), x)‖
        ∂(stepKernel (fun y => (∑ z, a z y ^ 2 * (v z : ℝ)).toNNReal) (by fun_prop) y) :=
      hΨ.norm.stronglyMeasurable.integral_kernel_prod_right'
    refine (integrable_map_measure hm1.aestronglyMeasurable hY.aemeasurable).2 ?_
    refine (hi.norm.mul_const C).mono' (hm1.comp_measurable hY).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    simp only [Function.comp, norm_mul, integral_const_mul]
    rw [norm_norm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (H (Y ω)))
    refine (Real.norm_of_nonneg (integral_nonneg fun x => ?_)).trans_le (hb (Y ω))
    exact abs_nonneg _
  refine ⟨hI.comp_measurable hpair, ?_⟩
  have e1 := integral_map hpair.aemeasurable hI.1
  rw [← e1]
  rw [key] at hI ⊢
  rw [Measure.integral_compProd hI]
  have hm2 : StronglyMeasurable fun y => ∫ x, H y * φ (∑ z, a z y ^ 2 * (v z : ℝ), x)
      ∂(stepKernel (fun y => (∑ z, a z y ^ 2 * (v z : ℝ)).toNNReal) (by fun_prop) y) :=
    hΨ.stronglyMeasurable.integral_kernel_prod_right'
  rw [integral_map hY.aemeasurable hm2.aestronglyMeasurable]
  simp only [integral_const_mul]
  rfl

end Fub

/-- The vector `(Δ z)` for `z ∈ J` is independent of the past `m`, and its entries are independent
centered Gaussian variables with variances `v z`. -/
structure IsStep (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω) (J : Finset ι)
    (Δ : ι → Ω → ℝ) (v : ι → ℝ≥0) : Prop where
  le : m ≤ mΩ
  meas : ∀ z, Measurable (Δ z)
  indep : Indep m (MeasurableSpace.comap (fun ω (z : J) => Δ z ω) inferInstance) P
  law : ∀ a : ι → ℝ, P.map (fun ω => ∑ z ∈ J, a z * Δ z ω) =
    gaussianReal 0 (∑ z ∈ J, a z ^ 2 * v z).toNNReal

/-- The linear combination of the step with coefficients `a`. -/
def lin (J : Finset ι) (a Δ : ι → Ω → ℝ) (ω : Ω) : ℝ := ∑ z ∈ J, a z ω * Δ z ω

/-- The conditional variance of `lin`. -/
def quad (J : Finset ι) (a : ι → Ω → ℝ) (v : ι → ℝ≥0) (ω : Ω) : ℝ := ∑ z ∈ J, a z ω ^ 2 * v z

theorem quad_nonneg (J : Finset ι) (a : ι → Ω → ℝ) (v : ι → ℝ≥0) (ω : Ω) : 0 ≤ quad J a v ω :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem quad_le {J : Finset ι} {a : ι → Ω → ℝ} {v : ι → ℝ≥0} {C : ℝ} (h : ∀ z ω, |a z ω| ≤ C)
    (ω : Ω) : quad J a v ω ≤ C ^ 2 * ∑ z ∈ J, (v z : ℝ) := by
  rw [quad, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (v z).2
  exact sq_le_sq' (by linarith [neg_abs_le (a z ω), h z ω]) ((le_abs_self _).trans (h z ω))

variable {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι}
  {Δ : ι → Ω → ℝ} {v : ι → ℝ≥0}

theorem measurable_quad {a : ι → Ω → ℝ} (ha : ∀ z, Measurable[m] (a z)) :
    Measurable[m] (quad J a v) := by
  unfold quad
  exact Finset.measurable_fun_sum _ fun z _ => ((ha z).pow_const 2).mul_const _

omit [IsProbabilityMeasure P] in
theorem IsStep.measurable_lin (h : IsStep m P J Δ v) {a : ι → Ω → ℝ}
    (ha : ∀ z, Measurable[m] (a z)) : Measurable (lin J a Δ) := by
  unfold lin
  exact Finset.measurable_fun_sum _ fun z _ => ((ha z).mono h.le le_rfl).mul (h.meas z)

/-- Integrate out one step: for an integrable factor `H` of the past, coefficients `a` that are
measurable in the past, and a function `φ` whose absolute Gaussian integrals are bounded. -/
theorem IsStep.integral_mul (h : IsStep m P J Δ v) {a : ι → Ω → ℝ}
    (ha : ∀ z, Measurable[m] (a z)) {H : Ω → ℝ} (hH : Measurable[m] H) (hi : Integrable H P)
    {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hint : ∀ ω, Integrable (fun x => φ (quad J a v ω, x)) (gaussianReal 0 (quad J a v ω).toNNReal))
    (hb : ∀ ω, ∫ x, |φ (quad J a v ω, x)| ∂gaussianReal 0 (quad J a v ω).toNNReal ≤ C) :
    Integrable (fun ω => H ω * φ (quad J a v ω, lin J a Δ ω)) P ∧
      ∫ ω, H ω * φ (quad J a v ω, lin J a Δ ω) ∂P =
        ∫ ω, H ω * ∫ x, φ (quad J a v ω, x) ∂gaussianReal 0 (quad J a v ω).toNNReal ∂P := by
  have hid : @Measurable Ω Ω mΩ m id := measurable_id'' h.le
  have hV : Measurable fun ω (z : J) => Δ z ω := measurable_pi_iff.2 fun z => h.meas z
  have hsum : ∀ ω, ∑ z : J, a z ω * Δ z ω = lin J a Δ ω := fun ω =>
    Finset.sum_coe_sort J fun z => a z ω * Δ z ω
  have hsum2 : ∀ ω, ∑ z : J, a z ω ^ 2 * (v z : ℝ) = quad J a v ω := fun ω =>
    Finset.sum_coe_sort J fun z => a z ω ^ 2 * (v z : ℝ)
  have hlaw : ∀ b : J → ℝ, P.map (fun ω => ∑ z : J, b z * Δ z ω) =
      gaussianReal 0 (∑ z : J, b z ^ 2 * v z).toNNReal := by
    classical
    intro b
    have := h.law fun z => if hz : z ∈ J then b ⟨z, hz⟩ else 0
    rw [← Finset.sum_coe_sort J] at this
    simp only [← Finset.sum_coe_sort J (fun z => (if hz : z ∈ J then b ⟨z, hz⟩ else 0) * Δ z _)]
      at this
    simpa using this
  have hind : @IndepFun Ω Ω (J → ℝ) mΩ m _ id (fun ω (z : J) => Δ z ω) P := by
    refine (@IndepFun_iff_Indep Ω Ω (J → ℝ) mΩ m _ id _ P).2 ?_
    rw [MeasurableSpace.comap_id]
    exact h.indep
  have := @integral_mul_of_indep Ω ι Ω m mΩ P _ J id hid (fun ω (z : J) => Δ z ω) hV hind
    (fun z => v z) hlaw (fun z => a z) (fun z => ha z) H hH hi φ hφ C (quad J a v) hsum2 hint hb
  simpa only [id, hsum] using this

end StepDensity

end ConditionalDriftTestPower
