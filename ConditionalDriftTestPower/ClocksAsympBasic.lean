/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksSkellam

/-!
# Basic limits along a clock regime

Along a regime `m, n, h → ∞` one has `√(2^m) / n → 0` and `m / √n → 0`. For every fixed
`k : ℕ`, both `m^k / √(2^m) → 0` and `m^k / n → 0` hold.
If the limit `λ` of `n / 2^m` is not zero, then `2^m / n → λ⁻¹`.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks.Asymp

open Filter Topology
open scoped ENNReal NNReal

variable {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {lam : ℝ≥0∞}

/-- For `n ≥ 2` the pair clock is at least `n² / (4 · 2^m)`. -/
theorem le_pairClock (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / (4 * 2 ^ m) ≤ pairClock m n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (0 : ℝ) < 2 ^ m := by positivity
  rw [pairClock, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ n) (sub_nonneg.2 hn')) hD.le]

/-- The pair clock is at most `n² / (2 · 2^m)`. -/
theorem pairClock_le (m n : ℕ) : pairClock m n ≤ (n : ℝ) ^ 2 / (2 * 2 ^ m) := by
  rw [pairClock]
  gcongr
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem eventually_two_le (h : ClockRegime l m n lam) : ∀ᶠ i in l, 2 ≤ n i :=
  h.length.eventually_ge_atTop 2

theorem tendsto_length_real (h : ClockRegime l m n lam) :
    Tendsto (fun i => (n i : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp h.length

theorem tendsto_one_div_length (h : ClockRegime l m n lam) :
    Tendsto (fun i => 1 / (n i : ℝ)) l (𝓝 0) :=
  (tendsto_length_real h).const_div_atTop 1

/-- Along a regime `√(2^m) / n → 0`. -/
theorem tendsto_root_div_length (h : ClockRegime l m n lam) :
    Tendsto (fun i => √(2 ^ m i : ℝ) / n i) l (𝓝 0) := by
  have h1 : Tendsto (fun i => (2 ^ m i : ℝ) / (n i : ℝ) ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_
      (h.clock.const_div_atTop 1)
    filter_upwards [eventually_two_le h, h.clock.eventually_gt_atTop 0] with i hi hc
    have hn : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
    have hD : (0 : ℝ) < 2 ^ m i := by positivity
    have h2 := pairClock_le (m i) (n i)
    rw [le_div_iff₀ (by positivity)] at h2
    rw [div_le_div_iff₀ (by positivity) hc]
    nlinarith [mul_pos hc hD]
  have h3 := h1.sqrt
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun i => ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Along a regime `m^k / √(2^m) → 0`. -/
theorem tendsto_pow_div_root (h : ClockRegime l m n lam) (k : ℕ) :
    Tendsto (fun i => (m i : ℝ) ^ k / √(2 ^ m i : ℝ)) l (𝓝 0) := by
  have h2 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ((tendsto_pow_const_div_const_pow_of_one_lt k h2).comp h.words).congr fun i => ?_
  have h3 : √(2 ^ m i : ℝ) = √2 ^ m i := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  rw [Function.comp_apply, h3]

/-- Along a regime `m^k / n → 0`. -/
theorem tendsto_pow_div_length (h : ClockRegime l m n lam) (k : ℕ) :
    Tendsto (fun i => (m i : ℝ) ^ k / n i) l (𝓝 0) := by
  have h1 := (tendsto_pow_div_root h k).mul (tendsto_root_div_length h)
  rw [mul_zero] at h1
  refine h1.congr fun i => ?_
  have hD : √(2 ^ m i : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_cancel₀ hD]

theorem tendsto_words_div_length (h : ClockRegime l m n lam) :
    Tendsto (fun i => (m i : ℝ) / n i) l (𝓝 0) := by
  simpa using tendsto_pow_div_length h 1

/-- Along a regime `m / √n → 0`. -/
theorem tendsto_words_div_root (h : ClockRegime l m n lam) :
    Tendsto (fun i => (m i : ℝ) / √(n i : ℝ)) l (𝓝 0) := by
  have h1 := (tendsto_pow_div_length h 2).sqrt
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun i => ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Along a regime `1 / √(2^m) → 0`. -/
theorem tendsto_one_div_root (h : ClockRegime l m n lam) :
    Tendsto (fun i => 1 / √(2 ^ m i : ℝ)) l (𝓝 0) := by
  simpa using tendsto_pow_div_root h 0

/-- Along a regime `1 / 2^m → 0`. -/
theorem tendsto_one_div_pow (h : ClockRegime l m n lam) :
    Tendsto (fun i => 1 / (2 ^ m i : ℝ)) l (𝓝 0) := by
  have h1 := (tendsto_one_div_root h).mul (tendsto_one_div_root h)
  rw [mul_zero] at h1
  refine h1.congr fun i => ?_
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), one_mul]

/-- Along a regime `√(1 + m² / n) → 1`. -/
theorem tendsto_root_one_add (h : ClockRegime l m n lam) :
    Tendsto (fun i => √(1 + (m i : ℝ) ^ 2 / n i)) l (𝓝 1) := by
  simpa using ((tendsto_pow_div_length h 2).const_add 1).sqrt

/-- At zero density `n / 2^m → 0`. -/
theorem tendsto_ratio_zero (h : ClockRegime l m n 0) :
    Tendsto (fun i => (n i : ℝ) / 2 ^ m i) l (𝓝 0) := by
  simpa using Skellam.tendsto_density h ENNReal.zero_ne_top

/-- Along a regime with `λ ≠ 0` the ratios `2^m / n` tend to `λ⁻¹`, read as `0` for `λ = ∞`. -/
theorem tendsto_inv_ratio (h : ClockRegime l m n lam) (h0 : lam ≠ 0) :
    Tendsto (fun i => (2 ^ m i : ℝ) / n i) l (𝓝 (lam⁻¹).toReal) := by
  have h1 := (ENNReal.tendsto_toReal (ENNReal.inv_ne_top.2 h0)).comp h.density.inv
  refine h1.congr fun i => ?_
  simp [ENNReal.toReal_inv, ENNReal.toReal_div]

/-- Along a clock regime, if `B ≥ 0`, `g → 0` and `B · 4 · 2^m / n² ≤ g` at every index with
`n ≥ 2`, then `B / h → 0`. -/
theorem tendsto_div_pairClock (h : ClockRegime l m n lam) {B g : ι → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hg : Tendsto g l (𝓝 0))
    (hle : ∀ i, 2 ≤ n i → B i * (4 * 2 ^ m i / (n i : ℝ) ^ 2) ≤ g i) :
    Tendsto (fun i => B i / pairClock (m i) (n i)) l (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [h.clock.eventually_gt_atTop 0] with i hc
    exact div_nonneg (hB i) hc.le
  · filter_upwards [eventually_two_le h] with i hi
    have hn : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
    refine le_trans ?_ (hle i hi)
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (hB i)
    rw [← inv_div]
    exact inv_anti₀ (by positivity) (le_pairClock (m i) hi)

/-- Moving a nonnegative factor under the root. -/
theorem sqrt_mul_eq {X Y c : ℝ} (hc : 0 ≤ c) (h : X * c ^ 2 = Y) : √X * c = √Y := by
  rw [← h, Real.sqrt_mul' _ (sq_nonneg c), Real.sqrt_sq hc]

end ConditionalDriftTestPower.Clocks.Asymp
