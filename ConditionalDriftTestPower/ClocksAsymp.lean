/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksAsympAlgebra

/-!
# Asymptotics of the explicit clock bounds

Take a regime `m, n, h → ∞` with `n / 2^m → λ`. The fourth-moment bound for the visit counts is
`o(h^{3/2})`. The bounds for the errors of the clocks are `o(h)`, each for the values of `λ` in its
theorem. Note that `h → ∞` gives `n² ≥ 2^m` eventually, hence `m^k / n → 0` for each fixed `k`.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks

open Filter Topology
open scoped ENNReal NNReal

variable {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {lam : ℝ≥0∞}

namespace Asymp

theorem length_pos {k : ℕ} (hk : 2 ≤ k) : (0 : ℝ) < k := by
  exact_mod_cast (by omega : 0 < k)

/-- For `n ≥ 2` the power `h^{3/2}` is at least `n³ / (8 · 2^m · √(2^m))`. -/
theorem le_pairClock_mul_sqrt (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 3 / (8 * (2 ^ m * √(2 ^ m : ℝ))) ≤ pairClock m n * √(pairClock m n) := by
  have h1 := le_pairClock m hn
  have h2 : (n : ℝ) / (2 * √(2 ^ m : ℝ)) ≤ √(pairClock m n) := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h1)
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (4 * 2 ^ m) := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul h1 h2 (by positivity) (h3.trans h1))
  rw [div_mul_div_comm]
  congr 1
  ring

end Asymp

open Asymp

/-- The fourth-moment bound is `o(h^{3/2})`. -/
theorem tendsto_bound_fourth (h : ClockRegime l m n lam) :
    Tendsto (fun i => (n i : ℝ) * (8 * (((n i : ℝ) + 12 * (n i : ℝ) * ((n i : ℝ) + (m i : ℝ) ^ 2) /
      2 ^ m i) / 2 ^ m i) + 8 * (m i : ℝ) ^ 4 / 2 ^ m i) /
      (pairClock (m i) (n i) * √(pairClock (m i) (n i)))) l (𝓝 0) := by
  have hg : Tendsto (fun i => 64 * (√(2 ^ m i : ℝ) / n i) +
      768 * (1 / √(2 ^ m i : ℝ) + (m i : ℝ) ^ 2 / n i * (1 / √(2 ^ m i : ℝ))) +
      64 * ((m i : ℝ) ^ 4 / n i * (√(2 ^ m i : ℝ) / n i))) l (𝓝 0) := by
    have h1 := ((tendsto_root_div_length h).const_mul 64).add
      (((tendsto_one_div_root h).add
        ((tendsto_pow_div_length h 2).mul (tendsto_one_div_root h))).const_mul 768)
    simpa using h1.add
      (((tendsto_pow_div_length h 4).mul (tendsto_root_div_length h)).const_mul 64)
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [h.clock.eventually_gt_atTop 0] with i hc
    positivity
  · filter_upwards [eventually_two_le h] with i hi
    have hn := length_pos hi
    rw [← fourth_eq hn (by positivity : (0 : ℝ) < 2 ^ m i), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← inv_div]
    exact inv_anti₀ (by positivity) (le_pairClock_mul_sqrt (m i) hi)

/-- The bound for the first `√n` steps is `o(h)`. -/
theorem tendsto_bound_early (h : ClockRegime l m n lam) :
    Tendsto (fun i => (Nat.sqrt (n i) : ℝ) * (2 * ((Nat.sqrt (n i) : ℝ) + (m i : ℝ) ^ 2) /
      2 ^ m i) / pairClock (m i) (n i)) l (𝓝 0) := by
  have hr : Tendsto (fun i => 1 / √(n i : ℝ)) l (𝓝 0) := by
    simpa using (tendsto_one_div_length h).sqrt
  refine tendsto_div_pairClock h (fun i => by positivity)
    (g := fun i => 8 * (1 / (n i : ℝ) + (m i : ℝ) ^ 2 / n i * (1 / √(n i : ℝ)))) ?_ fun i hi => ?_
  · simpa using
      ((tendsto_one_div_length h).add ((tendsto_pow_div_length h 2).mul hr)).const_mul 8
  · rw [← early_eq (D := 2 ^ m i) (length_pos hi) (by positivity)]
    have hs : (Nat.sqrt (n i) : ℝ) ≤ √(n i : ℝ) := Real.nat_sqrt_le_real_sqrt
    gcongr

/-- At infinite density the first-moment bound is `o(h)`. -/
theorem tendsto_bound_cost (h : ClockRegime l m n ⊤) :
    Tendsto (fun i => (n i : ℝ) * √(2 * ((n i : ℝ) + (m i : ℝ) ^ 2) / 2 ^ m i) /
      pairClock (m i) (n i)) l (𝓝 0) := by
  refine tendsto_div_pairClock h (fun i => by positivity) ?_
    fun i hi => (cost_eq (length_pos hi) (by positivity)).le
  have h1 := ((tendsto_inv_ratio h ENNReal.top_ne_zero).const_mul 2).mul
    ((tendsto_pow_div_length h 2).const_add 1)
  simpa using h1.sqrt.const_mul 4

/-- At zero density the bound for the total clock is `o(h)`. -/
theorem tendsto_bound_sparse_total (h : ClockRegime l m n 0) :
    Tendsto (fun i => ((n i : ℝ) * (2 * ((m i : ℝ) * √(n i : ℝ) / 2 ^ m i) +
      (m i : ℝ) ^ 2 / 2 ^ m i + (n i : ℝ) ^ 2 / (2 ^ m i) ^ 2 + (m i : ℝ) / 2 ^ m i) +
      8 * √((n i : ℝ) * ((n i : ℝ) + (m i : ℝ) ^ 2)) / √(2 ^ m i)) / pairClock (m i) (n i)) l
      (𝓝 0) := by
  refine tendsto_div_pairClock h (fun i => by positivity) ?_
    fun i hi => (sparse_total_eq (length_pos hi) (by positivity)).le
  have h1 := ((((tendsto_words_div_root h).const_mul 8).add
    ((tendsto_pow_div_length h 2).const_mul 4)).add ((tendsto_ratio_zero h).const_mul 4)).add
    ((tendsto_words_div_length h).const_mul 4)
  simpa using h1.add
    (((tendsto_root_div_length h).mul (tendsto_root_one_add h)).const_mul 32)

/-- At zero density the bound on the mean absolute difference between the count of `|T_t| = 1`
and `∑ T_t²` is `o(h)`. -/
theorem tendsto_bound_sparse_chan (h : ClockRegime l m n 0) :
    Tendsto (fun i => (n i : ℝ) * ((m i : ℝ) / 2 ^ m i + 2 * ((n i : ℝ) ^ 2 / (2 ^ m i) ^ 2) +
      (2 * ((m i : ℝ) * √(n i : ℝ) / 2 ^ m i) + (m i : ℝ) ^ 2 / 2 ^ m i)) /
      pairClock (m i) (n i)) l (𝓝 0) := by
  refine tendsto_div_pairClock h (fun i => by positivity) ?_
    fun i hi => (sparse_chan_eq (length_pos hi) (by positivity)).le
  simpa using ((((tendsto_words_div_length h).const_mul 4).add
    ((tendsto_ratio_zero h).const_mul 8)).add ((tendsto_words_div_root h).const_mul 8)).add
    ((tendsto_pow_div_length h 2).const_mul 4)

/-- At positive density the bound for the total clock is `o(h)`. -/
theorem tendsto_bound_dense_total (h : ClockRegime l m n lam) (h0 : lam ≠ 0) :
    Tendsto (fun i => ((n i : ℝ) * (2 * ((m i : ℝ) * √(n i : ℝ) / 2 ^ m i) +
      (m i : ℝ) ^ 2 / 2 ^ m i) +
      √(2 * (m i : ℝ) * ((n i : ℝ) * (4 * (((n i : ℝ) + 12 * (n i : ℝ) *
        ((n i : ℝ) + (m i : ℝ) ^ 2) / 2 ^ m i) / 2 ^ m i)))) +
      (n i : ℝ) * √(8 * ((n i : ℝ) * (2 * ((n i : ℝ) + (m i : ℝ) ^ 2) / 2 ^ m i))) / 2 ^ m i +
      (n i : ℝ) * (m i : ℝ) / 2 ^ m i) / pairClock (m i) (n i)) l (𝓝 0) := by
  refine tendsto_div_pairClock h (fun i => by positivity) ?_
    fun i hi => (dense_total_eq (length_pos hi) (by positivity)).le
  have h1 := ((tendsto_words_div_root h).const_mul 8).add
    ((tendsto_pow_div_length h 2).const_mul 4)
  have h2 := ((((tendsto_words_div_length h).mul (tendsto_inv_ratio h h0)).add
    (((tendsto_words_div_length h).add ((tendsto_pow_div_length h 3).mul
      (tendsto_one_div_length h))).const_mul 12)).const_mul 8).sqrt.const_mul 4
  have h3 := ((tendsto_one_div_pow h).mul
    ((tendsto_pow_div_length h 2).const_add 1)).sqrt.const_mul 16
  simpa using ((h1.add h2).add h3).add ((tendsto_words_div_length h).const_mul 4)

/-- At positive density the bound for the channel counts is `o(h)`. -/
theorem tendsto_bound_chan (h : ClockRegime l m n lam) (h0 : lam ≠ 0) :
    Tendsto (fun i => ((n i : ℝ) * (m i : ℝ) / 2 ^ m i + √(2 * (m i : ℝ) * (n i : ℝ)) +
      (n i : ℝ) * (40 * ((m i : ℝ) * (n i : ℝ) / (2 ^ m i) ^ 2 +
        √((m i : ℝ) * (n i : ℝ)) / 2 ^ m i))) / pairClock (m i) (n i)) l (𝓝 0) := by
  refine tendsto_div_pairClock h (fun i => by positivity) ?_
    fun i hi => (chan_eq (length_pos hi) (by positivity)).le
  have h1 := (tendsto_inv_ratio h h0).mul ((tendsto_words_div_length h).const_mul 2).sqrt
  have h2 := (Skellam.tendsto_words h).add (tendsto_words_div_length h).sqrt
  simpa using (((tendsto_words_div_length h).const_mul 4).add (h1.const_mul 4)).add
    (h2.const_mul 160)

/-- The pair clock of the first `⌊n x⌋` steps, relative to `h`, tends to `x²`. -/
theorem tendsto_prefix_clock (h : ClockRegime l m n lam) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => (⌊(n i : ℝ) * x⌋₊ : ℝ) * ((⌊(n i : ℝ) * x⌋₊ : ℝ) - 1) / (2 * 2 ^ m i) /
      pairClock (m i) (n i)) l (𝓝 (x ^ 2)) := by
  have h1 : Tendsto (fun i => (⌊(n i : ℝ) * x⌋₊ : ℝ) / n i) l (𝓝 x) := by
    refine ((tendsto_nat_floor_mul_div_atTop hx.1).comp (tendsto_length_real h)).congr fun i => ?_
    rw [Function.comp_apply, mul_comm]
  have h2 := (h1.mul (h1.sub (tendsto_one_div_length h))).div
    ((tendsto_one_div_length h).const_sub 1) (by norm_num)
  rw [sub_zero, sub_zero, div_one, ← sq] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_two_le h] with i hi
  have hi' : (2 : ℝ) ≤ n i := by exact_mod_cast hi
  have h3 : (n i : ℝ) ≠ 0 := by linarith
  have h4 : (n i : ℝ) - 1 ≠ 0 := by linarith
  have h5 : (1 : ℝ) - 1 / n i = (n i - 1) / n i := by
    field_simp
  rw [Pi.div_apply, pairClock, h5]
  field_simp

end ConditionalDriftTestPower.Clocks
