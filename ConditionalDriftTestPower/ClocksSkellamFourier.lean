/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClockBasics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Fourier formula for the Skellam probabilities
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks.Skellam

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- `∫_{-π}^{π} cos (p u) du` is `2 π` for `p = 0` and `0` for every other integer `p`. -/
theorem integral_cos_int (p : ℤ) :
    ∫ u in -Real.pi..Real.pi, Real.cos (p * u) = if p = 0 then 2 * Real.pi else 0 := by
  split_ifs with hp
  · subst hp
    simp
    ring
  · have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    rw [intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) hp', integral_cos, mul_neg,
      Real.sin_neg, Real.sin_int_mul_pi]
    simp

/-- The cosines are orthogonal on `[-π, π]`. -/
theorem integral_cos_mul_cos (k : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    ∫ u in -Real.pi..Real.pi, Real.cos (k * u) * Real.cos (j * u) =
      if k.natAbs = j then Real.pi else 0 := by
  have h : ∀ u : ℝ, Real.cos (k * u) * Real.cos (j * u) =
      (Real.cos (((k - j : ℤ) : ℝ) * u) + Real.cos (((k + j : ℤ) : ℝ) * u)) / 2 := fun u => by
    push_cast
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  simp only [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_int, integral_cos_int]
  split_ifs <;> first | omega | ring

/-- The characteristic function of the Poisson law, as an integral over `ℕ`. -/
theorem integral_cexp_poisson (r : ℝ≥0) (t : ℝ) :
    ∫ a : ℕ, Complex.exp ((t * a : ℝ) * Complex.I) ∂poissonMeasure r =
      Complex.exp (r * (Complex.exp (t * Complex.I) - 1)) := by
  rw [← charFun_map_cast_poissonMeasure, charFun_apply, integral_map .of_discrete (by fun_prop)]
  simp [mul_comm]

/-- The mean of `cos (u (a - b))` for independent Poisson variables `a, b` of mean `y / 2`. -/
theorem integral_cos_sub (y : ℝ≥0) (u : ℝ) :
    ∫ z : ℕ × ℕ, Real.cos (((z.1 - z.2 : ℤ) : ℝ) * u)
      ∂((poissonMeasure (y / 2)).prod (poissonMeasure (y / 2))) =
      Real.exp (y * (Real.cos u - 1)) := by
  have h := integral_prod_mul (μ := poissonMeasure (y / 2)) (ν := poissonMeasure (y / 2))
    (fun a : ℕ => Complex.exp ((u * a : ℝ) * Complex.I))
    (fun a : ℕ => Complex.exp (((-u) * a : ℝ) * Complex.I))
  rw [integral_cexp_poisson, integral_cexp_poisson, ← Complex.exp_add] at h
  have he : ((y / 2 : ℝ≥0) : ℂ) * (Complex.exp (u * Complex.I) - 1) +
      ((y / 2 : ℝ≥0) : ℂ) * (Complex.exp ((-u : ℝ) * Complex.I) - 1) =
      ((y * (Real.cos u - 1) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.cos]
    ring
  rw [he, ← Complex.ofReal_exp] at h
  have hi : Integrable (fun z : ℕ × ℕ => Complex.exp ((u * z.1 : ℝ) * Complex.I) *
      Complex.exp (((-u) * z.2 : ℝ) * Complex.I))
      ((poissonMeasure (y / 2)).prod (poissonMeasure (y / 2))) := by
    refine Integrable.of_bound .of_discrete 1 (ae_of_all _ fun z => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 := integral_re hi
  rw [h] at h2
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h2
  rw [← h2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only []
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
  congr 1
  push_cast
  ring

/-- The Skellam probabilities are Fourier coefficients of `exp (y (cos u - 1))`, for `j ≥ 1`. -/
theorem skellamProb_eq (y : ℝ≥0) {j : ℕ} (hj : 1 ≤ j) :
    skellamProb y j =
      (∫ u in -Real.pi..Real.pi, Real.exp (y * (Real.cos u - 1)) * Real.cos (j * u)) / Real.pi := by
  rw [eq_div_iff Real.pi_ne_zero]
  simp only [← integral_cos_sub, ← integral_mul_const]
  rw [intervalIntegral_integral_swap]
  · simp only [integral_cos_mul_cos _ hj]
    rw [skellamProb, ← integral_indicator_one (Set.to_countable _).measurableSet,
      ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hz : |(z.1 : ℤ) - (z.2 : ℤ)| = (j : ℤ) ↔ ((z.1 : ℤ) - (z.2 : ℤ)).natAbs = j := by
      rw [Int.abs_eq_natAbs, Nat.cast_inj]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hz, Pi.one_apply]
    split_ifs <;> simp
  · have : IsFiniteMeasure (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
      rw [Set.uIoc]
      infer_instance
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun z => ?_)
    · refine measurable_from_prod_countable_left fun z => ?_
      simp only [Function.uncurry]
      fun_prop
    · simp only [Function.uncurry, norm_mul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (Real.abs_cos_le_one _)

/-- For `c ∈ [-2, 0]` the map `y ↦ exp (y c)` is `2`-Lipschitz on `[0, ∞)`. -/
theorem abs_exp_mul_sub_le {c y z : ℝ} (hc : c ≤ 0) (hc2 : -2 ≤ c) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |Real.exp (y * c) - Real.exp (z * c)| ≤ 2 * |y - z| := by
  wlog h : y ≤ z generalizing y z
  · rw [abs_sub_comm, abs_sub_comm y]
    exact this hz hy (le_of_not_ge h)
  have h1 : Real.exp (z * c) ≤ Real.exp (y * c) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (y * c) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h3 : Real.exp (z * c) = Real.exp (y * c) * Real.exp ((z - y) * c) := by
    rw [← Real.exp_add]
    ring_nf
  have h4 := Real.add_one_le_exp ((z - y) * c)
  rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonpos (sub_nonpos.2 h), h3]
  have h5 := Real.exp_pos (y * c)
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ c + 2),
    mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 hc)]

/-- For `j ≥ 1`, `skellamProb y j` is `4`-Lipschitz in `y`, the sum of the Poisson means. -/
theorem abs_skellamProb_sub_le (y z : ℝ≥0) {j : ℕ} (hj : 1 ≤ j) :
    |skellamProb y j - skellamProb z j| ≤ 4 * |(y : ℝ) - z| := by
  rw [skellamProb_eq y hj, skellamProb_eq z hj, ← sub_div, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), abs_div, abs_of_pos Real.pi_pos,
    div_le_iff₀ Real.pi_pos]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (C := 2 * |(y : ℝ) - z|) (f := fun u => Real.exp (y * (Real.cos u - 1)) * Real.cos (j * u) -
      Real.exp (z * (Real.cos u - 1)) * Real.cos (j * u)) fun u _ => by
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
        exact abs_exp_mul_sub_le (by linarith [Real.cos_le_one u])
          (by linarith [Real.neg_one_le_cos u]) y.2 z.2
  rw [Real.norm_eq_abs, sub_neg_eq_add,
    abs_of_pos (add_pos Real.pi_pos Real.pi_pos)] at h
  linarith

end ConditionalDriftTestPower.Clocks.Skellam
