/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersField
public import ConditionalDriftTestPower.StepDensity

/-!
# Exponential densities shifted by a deterministic step function
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {p : Grid}

theorem mass_nonneg (p : Grid) (i : Fin p.size) (j : Channel lam) : 0 ≤ p.mass lam i j := by
  rw [← clockMeasure_real_cell]; exact measureReal_nonneg

theorem pastPaths_le (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (x : ℝ) : S.pastPaths lam x ≤ S.mΩ :=
  iSup_le fun a => iSup_le fun j => iSup_le fun y => (measurable_path S lam a j y).comap_le

/-- The coefficient of the step function `f` on the paths of kind `price`. -/
noncomputable def stepCoeff (p : Grid) (f : Channel lam × ℝ → ℝ) (i : Fin p.size)
    (z : Score × Channel lam) : ℝ := if z.1 = .price then f (z.2, p.time i.succ) else 0

/-- The channels of `J` for the price paths. -/
def priceSet (J : Finset (Channel lam)) : Finset (Score × Channel lam) :=
  J.map ⟨Prod.mk .price, Prod.mk_right_injective _⟩

theorem stepCoeff_eq_zero {J : Finset (Channel lam)} {F : Finset ℝ} {f : Channel lam × ℝ → ℝ}
    (hf : IsStep J F f) (i : Fin p.size) {z : Score × Channel lam} (hz : z ∉ priceSet J) :
    stepCoeff p f i z = 0 := by
  rw [stepCoeff]
  split_ifs with h
  · refine hf.1 _ _ fun hj => hz ?_
    simp only [priceSet, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨z.2, hj, Prod.ext h.symm rfl⟩
  · rfl

/-- The step field obtained from `v` by adding `θ` times the value of `f` at the right endpoint
of each grid interval to the corresponding coefficient of `v` on each price channel in `J`. -/
noncomputable def shiftField (v : StepField S lam p) (J : Finset (Channel lam)) (F : Finset ℝ)
    (f : Channel lam × ℝ → ℝ) (hf : IsStep J F f) (θ : ℝ) : StepField S lam p where
  supp := v.supp ∪ priceSet J
  coeff i z ω := v.coeff i z ω + θ * stepCoeff p f i z
  past i z := (v.past i z).add_const _
  bdd := by
    obtain ⟨C, hC⟩ := v.bdd
    refine ⟨C + ∑ i, ∑ z ∈ priceSet J, |θ * stepCoeff p f i z|, fun i z ω => ?_⟩
    refine (abs_add_le _ _).trans (add_le_add (hC i z ω) ?_)
    have h0 : ∀ i, 0 ≤ ∑ z ∈ priceSet J, |θ * stepCoeff p f i z| := fun i =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_cases hz : z ∈ priceSet J
    · exact (Finset.single_le_sum (f := fun z => |θ * stepCoeff p f i z|)
        (fun _ _ => abs_nonneg _) hz).trans
        (Finset.single_le_sum (f := fun i => ∑ z ∈ priceSet J, |θ * stepCoeff p f i z|)
          (fun i _ => h0 i) (Finset.mem_univ i))
    · rw [stepCoeff_eq_zero hf i hz, mul_zero, abs_zero]
      exact Finset.sum_nonneg fun i _ => h0 i
  zero_off i z hz ω := by
    rw [Finset.notMem_union] at hz
    rw [v.zero_off i z hz.1 ω, stepCoeff_eq_zero hf i hz.2]; simp

/-- Sum over grid intervals and channels in `J` of the price coefficient of `v` multiplied by the
right-end value of `f` and the clock mass of the cell. -/
noncomputable def drift (v : StepField S lam p) (J : Finset (Channel lam))
    (f : Channel lam × ℝ → ℝ) (ω : S.Ω) : ℝ :=
  ∑ i, ∑ j ∈ J, v.coeff i (.price, j) ω * f (j, p.time i.succ) * p.mass lam i j

/-- Sums over the price part of the support. -/
theorem sum_supp_union {A : Finset (Score × Channel lam)} {J : Finset (Channel lam)}
    (G : Score × Channel lam → ℝ) (hG : ∀ z ∉ priceSet J, G z = 0) :
    ∑ z ∈ A ∪ priceSet J, G z = ∑ j ∈ J, G (.price, j) := by
  rw [← Finset.sum_subset Finset.subset_union_right fun z _ hz => hG z hz, priceSet,
    Finset.sum_map]
  rfl

theorem shiftField_density {J : Finset (Channel lam)} {F : Finset ℝ} {f : Channel lam × ℝ → ℝ}
    (hf : IsStep J F f) (hp : Adapted p F) (v : StepField S lam p) (θ : ℝ) (ω : S.Ω) :
    (shiftField v J F f hf θ).density ω = v.density ω *
      Real.exp (θ * ((detField S p J f).integral .price ω - drift v J f ω) -
        θ ^ 2 * (∫ z, f z ^ 2 ∂clockMeasure lam) / 2) := by
  have e1 : (shiftField v J F f hf θ).integral ω =
      v.integral ω + θ * (detField S p J f).integral .price ω := by
    show ∑ i, ∑ z ∈ v.supp ∪ priceSet J, (v.coeff i z ω + θ * stepCoeff p f i z) *
        p.incr S lam i z ω = ∑ i, ∑ z ∈ v.supp, v.coeff i z ω * p.incr S lam i z ω +
      θ * ∑ i : Fin p.size, ∑ j ∈ J, f (j, p.time i.succ) *
        (S.path lam .price j (p.time i.succ) ω - S.path lam .price j (p.time i.castSucc) ω)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · exact (Finset.sum_subset Finset.subset_union_left fun z _ hz => by
        rw [v.zero_off i z hz ω, zero_mul]).symm
    · rw [sum_supp_union _ fun z hz => by rw [stepCoeff_eq_zero hf i hz]; ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [stepCoeff, ite_true, Grid.incr]
      ring
  have e2 : (shiftField v J F f hf θ).energy ω = v.energy ω + 2 * θ * drift v J f ω +
      θ ^ 2 * ∫ z, f z ^ 2 ∂clockMeasure lam := by
    rw [(hf.map (fun _ x => x ^ 2) (by simp)).integral_eq hp]
    show ∑ i, ∑ z ∈ v.supp ∪ priceSet J, (v.coeff i z ω + θ * stepCoeff p f i z) ^ 2 *
        p.mass lam i z.2 = ∑ i, ∑ z ∈ v.supp, v.coeff i z ω ^ 2 * p.mass lam i z.2 + _ + _
    rw [drift, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∀ z : Score × Channel lam, (v.coeff i z ω + θ * stepCoeff p f i z) ^ 2 *
        p.mass lam i z.2 = v.coeff i z ω ^ 2 * p.mass lam i z.2 +
          (2 * θ * (v.coeff i z ω * stepCoeff p f i z * p.mass lam i z.2) +
            θ ^ 2 * (stepCoeff p f i z ^ 2 * p.mass lam i z.2)) := fun z => by ring
    simp only [e]
    rw [Finset.sum_add_distrib, add_assoc]
    congr 1
    · exact (Finset.sum_subset Finset.subset_union_left fun z _ hz => by
        rw [v.zero_off i z hz ω]; ring).symm
    · rw [sum_supp_union _ fun z hz => by rw [stepCoeff_eq_zero hf i hz]; ring,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [stepCoeff, ite_true]
  rw [StepField.density, StepField.density, ← Real.exp_add, e1, e2]
  congr 1
  ring

theorem measurable_drift (v : StepField S lam p) (J : Finset (Channel lam))
    (f : Channel lam × ℝ → ℝ) : Measurable (drift v J f) := by
  unfold drift
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact (((v.past i _).mono (pastPaths_le S lam _) le_rfl).mul_const _).mul_const _

theorem measurable_detField_integral (J : Finset (Channel lam)) (f : Channel lam × ℝ → ℝ)
    (a : Score) : Measurable ((detField S p J f).integral a) := by
  unfold SimpleField.integral
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact ((measurable_path S lam a j _).sub (measurable_path S lam a j _)).const_mul _

/-- When the price part of `v` is bounded by `c`, its integral against `f` is at most the cost
of `f`. -/
theorem drift_le {J : Finset (Channel lam)} {F : Finset ℝ} {f : Channel lam × ℝ → ℝ}
    (hf : IsStep J F f) (hp : Adapted p F) (v : StepField S lam p) {ζ : ℝ}
    (hv : ∀ i j ω, |v.coeff i (.price, j) ω| ≤ driftBound ζ lam j.1) (ω : S.Ω) :
    drift v J f ω ≤ ∫ z, driftBound ζ lam z.1.1 * |f z| ∂clockMeasure lam := by
  rw [(hf.map (fun j x => driftBound ζ lam j.1 * |x|) (by simp)).integral_eq hp, drift]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg p i j)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hv i j ω) (abs_nonneg _)

end ConditionalDriftTestPower.Filters
