/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClockBasics
public import ConditionalDriftTestPower.ClocksSkellamFourier
public import ConditionalDriftTestPower.ClocksSkellamRiemann
public import ConditionalDriftTestPower.RecordDefs
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Skellam probabilities as Fourier coefficients

`Pr(|U_y| = j) = π⁻¹ ∫_{-π}^{π} exp(y (cos u - 1)) cos(j u) du` for `j ≥ 1`. In a `ClockRegime` with
`0 < λ < ∞` the sums of these probabilities over the times up to `⌊n x⌋`, scaled by `j² / h`,
converge to the channel clock `A_j(x)`, for `j ≥ 1` and `0 ≤ x ≤ 1`.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- The cosines are orthogonal on `[-π, π]`. -/
theorem integral_cos_mul_cos (k : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    ∫ u in -Real.pi..Real.pi, Real.cos (k * u) * Real.cos (j * u) =
      if k.natAbs = j then Real.pi else 0 :=
  Skellam.integral_cos_mul_cos k hj

/-- The Skellam probabilities are Fourier coefficients of `exp (y (cos u - 1))`, for `j ≥ 1`. -/
theorem skellamProb_eq (y : ℝ≥0) {j : ℕ} (hj : 1 ≤ j) :
    skellamProb y j =
      (∫ u in -Real.pi..Real.pi, Real.exp (y * (Real.cos u - 1)) * Real.cos (j * u)) / Real.pi :=
  Skellam.skellamProb_eq y hj

namespace Skellam

/-- For `0 < λ < ∞` and `j ≥ 1` the map `y ↦ Pr(|U_{λ y⁺}| = j)` is `4 λ`-Lipschitz. -/
theorem abs_skellamProb_mul_sub_le (lam : ℝ≥0∞) {j : ℕ} (hj : 1 ≤ j) (a b : ℝ) :
    |skellamProb (lam.toNNReal * a.toNNReal) j - skellamProb (lam.toNNReal * b.toNNReal) j| ≤
      4 * lam.toReal * |a - b| := by
  refine (abs_skellamProb_sub_le _ _ hj).trans ?_
  have h0 : 0 ≤ lam.toReal := ENNReal.toReal_nonneg
  rw [NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, ENNReal.coe_toNNReal_eq_toReal, abs_mul,
    abs_of_nonneg h0, mul_assoc, Real.coe_toNNReal', Real.coe_toNNReal']
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs a b 0) h0) (by norm_num)

/-- Along a regime with `λ < ∞` the real ratios `n / 2^m` tend to `λ`. -/
theorem tendsto_density {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {lam : ℝ≥0∞}
    (h : ClockRegime l m n lam) (htop : lam ≠ ⊤) :
    Tendsto (fun i => (n i : ℝ) / 2 ^ m i) l (𝓝 lam.toReal) := by
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal htop).comp h.density

/-- Along a regime `m / 2^m → 0`. -/
theorem tendsto_words {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {lam : ℝ≥0∞}
    (h : ClockRegime l m n lam) : Tendsto (fun i => (m i : ℝ) / 2 ^ m i) l (𝓝 0) := by
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)).comp h.words
  simpa [Function.comp_def] using h1

/-- For `t < n` and `λ > 0` the points `(t - m)⁺ / (2^m λ)` and `t / n` differ by at most
`(m / 2^m + |n / 2^m - λ|) / λ`. -/
theorem abs_point_sub_le {m n t : ℕ} {c : ℝ} (hc : 0 < c) (ht : t < n) :
    |((t - m : ℕ) : ℝ) / 2 ^ m / c - t / n| ≤ (m / 2 ^ m + |(n : ℝ) / 2 ^ m - c|) / c := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le t).trans_lt ht
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have h1 : |((t - m : ℕ) : ℝ) / 2 ^ m - t / 2 ^ m| ≤ m / 2 ^ m := by
    rw [← sub_div, abs_div, abs_of_pos hp]
    gcongr
    have h2 : ((t - m : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t m
    have h3 : (t : ℝ) ≤ (t - m : ℕ) + m := by
      exact_mod_cast (by omega : t ≤ t - m + m)
    rw [abs_le]
    constructor <;> linarith
  have h2 : |(t : ℝ) / 2 ^ m - c * (t / n)| ≤ |(n : ℝ) / 2 ^ m - c| := by
    have h3 : (t : ℝ) / 2 ^ m - c * (t / n) = t / n * (n / 2 ^ m - c) := by
      field_simp
    rw [h3, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hn).2 ?_)
    exact_mod_cast ht.le
  have h3 : ((t - m : ℕ) : ℝ) / 2 ^ m / c - t / n =
      (((t - m : ℕ) : ℝ) / 2 ^ m - c * (t / n)) / c := by
    field_simp
  rw [h3, abs_div, abs_of_pos hc]
  gcongr
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- Along a regime with `0 < λ < ∞` the averages `n⁻¹ ∑_{t < ⌊n x⌋} Pr(|U_{(t-m)⁺/2^m}| = j)`,
for `j ≥ 1` and `0 ≤ x ≤ 1`, tend to `∫_0^x Pr(|U_{λ y}| = j) dy`. -/
theorem tendsto_average {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {lam : ℝ≥0∞}
    (h : ClockRegime l m n lam) (h0 : lam ≠ 0) (htop : lam ≠ ⊤) {j : ℕ} (hj : 1 ≤ j) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => (∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊,
      skellamProb (((t - m i : ℕ) : ℝ≥0) / 2 ^ m i) j) / n i) l
      (𝓝 (∫ y in (0 : ℝ)..x, skellamProb (lam.toNNReal * y.toNNReal) j)) := by
  have hc : 0 < lam.toReal := ENNReal.toReal_pos h0 htop
  have hδ : Tendsto (fun i => ((m i : ℝ) / 2 ^ m i + |(n i : ℝ) / 2 ^ m i - lam.toReal|) /
      lam.toReal) l (𝓝 0) := by
    have h1 := ((tendsto_density h htop).sub_const lam.toReal).abs
    simpa using ((tendsto_words h).add h1).div_const lam.toReal
  have hmain := tendsto_riemann_sum (C := 1) (abs_skellamProb_mul_sub_le lam hj) (by positivity)
    (fun a => by
      rw [skellamProb, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one) h.length hx
    (s := fun i t => ((t - m i : ℕ) : ℝ) / 2 ^ m i / lam.toReal) hδ
    fun i t ht => abs_point_sub_le hc ht
  refine hmain.congr fun i => ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [← NNReal.coe_inj, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal,
    Real.coe_toNNReal _ (by positivity), mul_div_cancel₀ _ hc.ne']
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]

/-- Along a regime with `0 < λ < ∞` the factor `n / h` tends to `2 / λ`. -/
theorem tendsto_length_div_pairClock {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {lam : ℝ≥0∞}
    (h : ClockRegime l m n lam) (h0 : lam ≠ 0) (htop : lam ≠ ⊤) :
    Tendsto (fun i => (n i : ℝ) / pairClock (m i) (n i)) l (𝓝 (2 / lam.toReal)) := by
  have hc : 0 < lam.toReal := ENNReal.toReal_pos h0 htop
  have hn' : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.length
  have h1 : Tendsto (fun i => (n i : ℝ) / 2 ^ m i * (1 - 1 / n i)) l (𝓝 lam.toReal) := by
    simpa using (tendsto_density h htop).mul ((hn'.const_div_atTop 1).const_sub 1)
  refine (tendsto_const_nhds (x := (2 : ℝ)) |>.div h1 hc.ne').congr' ?_
  filter_upwards [h.length.eventually_ge_atTop 2] with i hi
  have hi' : (2 : ℝ) ≤ n i := by exact_mod_cast hi
  have h2 : (n i : ℝ) ≠ 0 := by linarith
  have h3 : (n i : ℝ) - 1 ≠ 0 := by linarith
  have h4 : (1 : ℝ) - 1 / n i = (n i - 1) / n i := by
    field_simp
  rw [Pi.div_apply, pairClock, h4]
  field_simp

end Skellam

/-- The sums of the Skellam probabilities, scaled by `j² / h`, converge to the channel clock, along
a `ClockRegime` with `0 < λ < ∞`, for `j ≥ 1` and `0 ≤ x ≤ 1`. -/
theorem tendsto_clock_sum {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {lam : ℝ≥0∞}
    (h : ClockRegime l m n lam) (h0 : lam ≠ 0) (htop : lam ≠ ⊤) {j : ℕ} (hj : 1 ≤ j) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => (j : ℝ) ^ 2 / pairClock (m i) (n i) *
      ∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊, skellamProb (((t - m i : ℕ) : ℝ≥0) / 2 ^ m i) j) l
      (𝓝 (clock lam j x : ℝ)) := by
  have hcl : (clock lam j x : ℝ) = (j : ℝ) ^ 2 * (2 / lam.toReal) *
      ∫ y in (0 : ℝ)..x, skellamProb (lam.toNNReal * y.toNNReal) j := by
    rw [coe_clock lam j hx.1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hn : ¬(lam = 0 ∨ lam = ⊤) := not_or.2 ⟨h0, htop⟩
    simp only [clockDensity, ite_eq_right hn]
    ring
  rw [hcl]
  refine (((Skellam.tendsto_length_div_pairClock h h0 htop).const_mul ((j : ℝ) ^ 2)).mul
    (Skellam.tendsto_average h h0 htop hj hx)).congr' ?_
  filter_upwards [h.length.eventually_gt_atTop 0] with i hi
  have hi' : (n i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  field_simp

end ConditionalDriftTestPower.Clocks
