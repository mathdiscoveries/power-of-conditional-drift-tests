/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksEst2
public import ConditionalDriftTestPower.ClocksPsi
public import ConditionalDriftTestPower.ClocksAsymp

/-!
# The clock limits for fair sign strings

The prefix clocks of the visit counts of `m + n` fair signs converge in mean along every regime.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks

open Filter Topology Finset
open scoped ENNReal NNReal

theorem pairClock_nonneg (m n : ℕ) : 0 ≤ pairClock m n := by
  unfold pairClock
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)

theorem ev_div {N : ℕ} (F : (ℕ → ℤˣ) → ℝ) (c : ℝ) : ev N (fun s => F s / c) = ev N F / c := by
  rw [ev_congr fun s => div_eq_inv_mul _ _, ev_mul_left, div_eq_inv_mul]

theorem ev_abs_div_sub_le {N : ℕ} (F : (ℕ → ℤˣ) → ℝ) {P c q : ℝ} (hq : 0 < q) :
    ev N (fun s => |F s / q - c|) ≤ ev N (fun s => |F s - P|) / q + |P / q - c| := by
  have : ∀ s, |F s / q - c| ≤ |F s - P| / q + |P / q - c| := fun s => by
    have e : F s / q - c = (F s - P) / q + (P / q - c) := by field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hq]
  refine (ev_mono this).trans (le_of_eq ?_)
  rw [ev_add, ev_const, ev_div]

namespace Final

variable {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {lam : ℝ≥0∞}

theorem floor_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : ⌊(k : ℝ) * x⌋₊ ≤ k :=
  Nat.floor_le_of_le (by nlinarith [hx.1, hx.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

theorem eventually_pos (h : ClockRegime l m n lam) : ∀ᶠ i in l, 0 < pairClock (m i) (n i) :=
  h.clock.eventually_gt_atTop 0

/-- The mean distance of the total prefix clock from the expected number of matching pairs in the
prefix is `o(h)`. -/
theorem tendsto_ev_total_core (h : ClockRegime l m n lam) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => ev (m i + n i) (fun s => |∑ t ∈ range ⌊(n i : ℝ) * x⌋₊, tT s (m i) t ^ 2 -
      (⌊(n i : ℝ) * x⌋₊ : ℝ) * ((⌊(n i : ℝ) * x⌋₊ : ℝ) - 1) / (2 * 2 ^ m i)|) /
      pairClock (m i) (n i)) l (𝓝 0) := by
  have hnn : ∀ᶠ i in l, 0 ≤ ev (m i + n i) (fun s => |∑ t ∈ range ⌊(n i : ℝ) * x⌋₊,
      tT s (m i) t ^ 2 - (⌊(n i : ℝ) * x⌋₊ : ℝ) * ((⌊(n i : ℝ) * x⌋₊ : ℝ) - 1) /
      (2 * 2 ^ m i)|) / pairClock (m i) (n i) :=
    (eventually_pos h).mono fun i hi => div_nonneg (ev_nonneg fun s => abs_nonneg _) hi.le
  by_cases h0 : lam = 0
  · subst h0
    refine squeeze_zero' hnn ((eventually_pos h).mono fun i hi => ?_)
      (tendsto_bound_sparse_total h)
    exact div_le_div_of_nonneg_right
      (ev_sparse_total_le (N := m i + n i) (floor_le hx (n i)) (by omega)) hi.le
  · refine squeeze_zero' hnn ((eventually_pos h).mono fun i hi => ?_)
      (tendsto_bound_dense_total h h0)
    exact div_le_div_of_nonneg_right
      (ev_dense_total_le (N := m i + n i) (floor_le hx (n i)) (by omega)) hi.le

/-- The total prefix clock converges in mean to `x²`. -/
theorem tendsto_ev_total (h : ClockRegime l m n lam) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => ev (m i + n i) (fun s => |∑ t ∈ range ⌊(n i : ℝ) * x⌋₊,
      tT s (m i) t ^ 2 / pairClock (m i) (n i) - x ^ 2|)) l (𝓝 0) := by
  have hlim := (tendsto_ev_total_core h hx).add ((tendsto_prefix_clock h hx).sub_const (x ^ 2)).abs
  rw [sub_self, abs_zero, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun i => ev_nonneg fun s => abs_nonneg _)
    ((eventually_pos h).mono fun i hi => ?_) hlim
  rw [ev_congr fun s => by rw [← sum_div]]
  exact ev_abs_div_sub_le _ hi

/-- At zero density, for `x ∈ [0, 1]`, the number of times `t < ⌊nx⌋` with `|T_t| = 1`, divided
by `h`, converges in mean to `x²`. -/
theorem tendsto_ev_sparse_chan (h : ClockRegime l m n 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => ev (m i + n i) (fun s => |∑ t ∈ range ⌊(n i : ℝ) * x⌋₊,
      (if |tT s (m i) t| = 1 then (1 : ℝ) else 0) / pairClock (m i) (n i) - x ^ 2|)) l
      (𝓝 0) := by
  have hb : Tendsto (fun i => ev (m i + n i) (fun s => |∑ t ∈ range ⌊(n i : ℝ) * x⌋₊,
      (if |tT s (m i) t| = 1 then (1 : ℝ) else 0) - ∑ t ∈ range ⌊(n i : ℝ) * x⌋₊,
      tT s (m i) t ^ 2|) / pairClock (m i) (n i)) l (𝓝 0) := by
    refine squeeze_zero' ((eventually_pos h).mono fun i hi =>
      div_nonneg (ev_nonneg fun s => abs_nonneg _) hi.le)
      ((eventually_pos h).mono fun i hi => ?_) (tendsto_bound_sparse_chan h)
    exact div_le_div_of_nonneg_right
      (ev_sparse_chan_le (N := m i + n i) (floor_le hx (n i)) (by omega)) hi.le
  have hlim := hb.add (tendsto_ev_total h hx)
  rw [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun i => ev_nonneg fun s => abs_nonneg _)
    ((eventually_pos h).mono fun i hi => ?_) hlim
  rw [← ev_div, ← ev_add]
  refine ev_mono fun s => ?_
  rw [← sum_div, ← sum_div]
  set A := ∑ t ∈ range ⌊(n i : ℝ) * x⌋₊, (if |tT s (m i) t| = 1 then (1 : ℝ) else 0)
  set B := ∑ t ∈ range ⌊(n i : ℝ) * x⌋₊, tT s (m i) t ^ 2
  have e : A / pairClock (m i) (n i) - x ^ 2 =
      (A - B) / pairClock (m i) (n i) + (B / pairClock (m i) (n i) - x ^ 2) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_div, abs_of_pos hi]

/-- At intermediate density channel `j` gives the clock `A_j`. -/
theorem tendsto_ev_chan (h : ClockRegime l m n lam) (h0 : lam ≠ 0) (htop : lam ≠ ⊤) {j : ℕ}
    (hj : 1 ≤ j) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => ev (m i + n i) (fun s => |∑ t ∈ range ⌊(n i : ℝ) * x⌋₊,
      (j : ℝ) ^ 2 * (if |tT s (m i) t| = j then (1 : ℝ) else 0) / pairClock (m i) (n i) -
        (clock lam j x : ℝ)|)) l (𝓝 0) := by
  have hm : ∀ᶠ i in l, 1 ≤ m i := h.words.eventually_ge_atTop 1
  have hb : Tendsto (fun i => (j : ℝ) ^ 2 * (((n i : ℝ) * (m i : ℝ) / 2 ^ m i +
      √(2 * (m i : ℝ) * (n i : ℝ)) + (n i : ℝ) * (40 * ((m i : ℝ) * (n i : ℝ) / (2 ^ m i) ^ 2 +
        √((m i : ℝ) * (n i : ℝ)) / 2 ^ m i))) / pairClock (m i) (n i))) l (𝓝 0) := by
    simpa using (tendsto_bound_chan h h0).const_mul ((j : ℝ) ^ 2)
  have hs := ((tendsto_clock_sum h h0 htop hj hx).sub_const (clock lam j x : ℝ)).abs
  rw [sub_self, abs_zero] at hs
  have hlim := hb.add hs
  rw [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun i => ev_nonneg fun s => abs_nonneg _)
    (((eventually_pos h).and hm).mono fun i hi => ?_) hlim
  obtain ⟨hi, hmi⟩ := hi
  set T := ⌊(n i : ℝ) * x⌋₊
  set K := ∑ t ∈ range T, skellamProb (((t - m i : ℕ) : ℝ≥0) / 2 ^ m i) j
  have hpt : ∀ s, |∑ t ∈ range T, (j : ℝ) ^ 2 * (if |tT s (m i) t| = j then (1 : ℝ) else 0) /
      pairClock (m i) (n i) - (clock lam j x : ℝ)| ≤
      (j : ℝ) ^ 2 / pairClock (m i) (n i) *
        |∑ t ∈ range T, (if |tT s (m i) t| = j then (1 : ℝ) else 0) - K| +
      |(j : ℝ) ^ 2 / pairClock (m i) (n i) * K - (clock lam j x : ℝ)| := fun s => by
    have e : ∑ t ∈ range T, (j : ℝ) ^ 2 * (if |tT s (m i) t| = j then (1 : ℝ) else 0) /
        pairClock (m i) (n i) - (clock lam j x : ℝ) =
        (j : ℝ) ^ 2 / pairClock (m i) (n i) *
          (∑ t ∈ range T, (if |tT s (m i) t| = j then (1 : ℝ) else 0) - K) +
        ((j : ℝ) ^ 2 / pairClock (m i) (n i) * K - (clock lam j x : ℝ)) := by
      rw [← sum_div, ← mul_sum]
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (ev_mono hpt).trans ?_
  rw [ev_add, ev_const, ev_mul_left]
  have hc := ev_chan_count_le (N := m i + n i) (ℓ := m i) (n := n i) (T := T) (j := j) hmi hj
    (floor_le hx (n i)) (by omega)
  have hjp : (0 : ℝ) ≤ (j : ℝ) ^ 2 / pairClock (m i) (n i) := by positivity
  have := mul_le_mul_of_nonneg_left hc hjp
  refine add_le_add (this.trans (le_of_eq ?_)) le_rfl
  ring

end Final

end ConditionalDriftTestPower.Clocks
