/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.GaussianBasics
public import ConditionalDriftTestPower.EndpointClock

/-!
# Monotonicity of the clocks
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

theorem measurable_skellamProb (j : ℕ) : Measurable fun y => skellamProb y j := by
  have hp : ∀ a : ℕ, Measurable fun y : ℝ≥0 => poissonMeasure (y / 2) {a} := fun a => by
    simp only [poissonMeasure_singleton]
    fun_prop
  have h : ∀ y : ℝ≥0, ((poissonMeasure (y / 2)).prod (poissonMeasure (y / 2)))
      {a : ℕ × ℕ | |(a.1 : ℤ) - (a.2 : ℤ)| = (j : ℤ)} =
      ∑' a : ℕ × ℕ, Set.indicator {a : ℕ × ℕ | |(a.1 : ℤ) - (a.2 : ℤ)| = (j : ℤ)}
        (fun a => poissonMeasure (y / 2) {a.1} * poissonMeasure (y / 2) {a.2}) a := fun y => by
    rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ {a : ℕ × ℕ | |(a.1 : ℤ) - (a.2 : ℤ)| = (j : ℤ)}
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha, ← Measure.prod_prod,
        Set.singleton_prod_singleton]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
  simp only [skellamProb, measureReal_def, h]
  refine Measurable.ennreal_toReal (Measurable.tsum fun a => ?_)
  by_cases ha : a ∈ {a : ℕ × ℕ | |(a.1 : ℤ) - (a.2 : ℤ)| = (j : ℤ)}
  · simp only [Set.indicator_of_mem ha]
    exact (hp _).mul (hp _)
  · simp only [Set.indicator_of_notMem ha]
    exact measurable_const

theorem clockDensity_nonneg (lam : ℝ≥0∞) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ clockDensity lam j x := by
  rw [clockDensity]
  split_ifs
  · positivity
  · exact mul_nonneg (by positivity) measureReal_nonneg

theorem measurable_clockDensity (lam : ℝ≥0∞) (j : ℕ) : Measurable (clockDensity lam j) := by
  unfold clockDensity
  split_ifs
  · fun_prop
  · exact measurable_const.mul ((measurable_skellamProb j).comp (by fun_prop))

theorem abs_clockDensity_le (lam : ℝ≥0∞) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |clockDensity lam j x| ≤ C := by
  refine ⟨2 + 2 * (j : ℝ) ^ 2 / lam.toReal, by positivity, fun x hx => ?_⟩
  rw [abs_of_nonneg (clockDensity_nonneg lam j hx.1), clockDensity]
  have h2 : 0 ≤ 2 * (j : ℝ) ^ 2 / lam.toReal := by positivity
  split_ifs
  · linarith [hx.2]
  · have : skellamProb (lam.toNNReal * x.toNNReal) j ≤ 1 := measureReal_le_one
    nlinarith

theorem intervalIntegrable_clockDensity (lam : ℝ≥0∞) (j : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : IntervalIntegrable (clockDensity lam j) volume s t := by
  obtain ⟨C, -, hC⟩ := abs_clockDensity_le lam j
  refine (intervalIntegrable_const (c := C)).mono_fun'
    (measurable_clockDensity lam j).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun x hx => hC x ?_)
  have h := Set.uIoc_subset_uIcc hx
  exact ⟨(le_min hs.1 ht.1).trans h.1, h.2.trans (max_le hs.2 ht.2)⟩

theorem coe_clock (lam : ℝ≥0∞) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (clock lam j x : ℝ) = ∫ y in (0 : ℝ)..x, clockDensity lam j y :=
  Real.coe_toNNReal _ (intervalIntegral.integral_nonneg hx
    fun _ hy => clockDensity_nonneg lam j hy.1)

theorem clock_sub (lam : ℝ≥0∞) (j : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (clock lam j t : ℝ) - clock lam j s = ∫ y in s..t, clockDensity lam j y := by
  rw [coe_clock lam j (hs.trans hst), coe_clock lam j hs, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_clockDensity lam j ⟨le_rfl, zero_le_one⟩ ⟨hs.trans hst, ht⟩)
    (intervalIntegrable_clockDensity lam j ⟨le_rfl, zero_le_one⟩ ⟨hs, hst.trans ht⟩)]

theorem clock_mono (lam : ℝ≥0∞) (j : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    clock lam j s ≤ clock lam j t := by
  rw [← NNReal.coe_le_coe, ← sub_nonneg, clock_sub lam j hs hst ht]
  exact intervalIntegral.integral_nonneg hst fun y hy => clockDensity_nonneg lam j (hs.trans hy.1)

/-- The clocks are Lipschitz, so they have no jumps. -/
theorem clock_sub_le (lam : ℝ≥0∞) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      (clock lam j t : ℝ) - clock lam j s ≤ C * (t - s) := by
  obtain ⟨C, h0, hC⟩ := abs_clockDensity_le lam j
  refine ⟨C, h0, fun s t hs hst ht => ?_⟩
  rw [clock_sub lam j hs hst ht]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := C)
    (f := clockDensity lam j) fun x hx => by
      rw [Set.uIoc_of_le hst] at hx
      exact hC x ⟨hs.trans hx.1.le, hx.2.trans ht⟩
  rw [abs_of_nonneg (sub_nonneg.2 hst)] at h
  exact (le_abs_self _).trans h

end ConditionalDriftTestPower
