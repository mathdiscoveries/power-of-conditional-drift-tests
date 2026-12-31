/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksMoments

/-!
# The number of matching pairs

The number `L_ℓ` of matching pairs of words of length `ℓ` satisfies
`L_{ℓ+1} = L_ℓ / 2 + Z_ℓ / 2`, where `Z_ℓ = ∑_t T_ℓ(t) S_{t+ℓ}` has orthogonal terms. Telescoping
over the word length gives `‖L_m - T(T-1)/2^{m+1}‖₂ ≤ 8 √(T (T + m²) / 2^m)`.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks

open Finset

namespace Length

theorem tT_eq_sum (s : ℕ → ℤˣ) (k t : ℕ) :
    tT s k t = ∑ i ∈ range t, if Matches s k i t then sg s (i + k) else 0 := by
  rw [← wordSum_eq, wordSum]
  push_cast
  rfl

theorem cnt_succ (s : ℕ → ℤˣ) (k t : ℕ) :
    cnt s (k + 1) t = cnt s k t / 2 + tT s k t * sg s (t + k) / 2 := by
  rw [cnt, cnt, tT_eq_sum, sum_div, sum_mul, sum_div, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => ind_matches_succ s k i t

theorem cnt_zero (s : ℕ → ℤˣ) (t : ℕ) : cnt s 0 t = t := by
  have : ∀ i, Matches s 0 i t := fun i k hk => absurd hk (Nat.not_lt_zero k)
  simp [cnt, this]

theorem sum_range_id_real (T : ℕ) : ∑ t ∈ range T, (t : ℝ) = T * (T - 1) / 2 := by
  have h := Finset.sum_range_id_mul_two T
  have h' : ((∑ t ∈ range T, t : ℕ) : ℝ) * 2 = (T * (T - 1) : ℕ) := by exact_mod_cast h
  push_cast at h'
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    linarith

/-- The remainder `R_k = L_k - T(T-1)/2^{k+1}`. -/
noncomputable def rem (s : ℕ → ℤˣ) (T k : ℕ) : ℝ :=
  ∑ t ∈ range T, cnt s k t - (T : ℝ) * (T - 1) / (2 * 2 ^ k)

/-- The martingale term `Z_k`. -/
noncomputable def zk (s : ℕ → ℤˣ) (T k : ℕ) : ℝ := ∑ t ∈ range T, tT s k t * sg s (t + k)

theorem rem_zero (s : ℕ → ℤˣ) (T : ℕ) : rem s T 0 = 0 := by
  simp only [rem, cnt_zero, sum_range_id_real]
  ring

theorem rem_succ (s : ℕ → ℤˣ) (T k : ℕ) : rem s T (k + 1) = rem s T k / 2 + zk s T k / 2 := by
  simp only [rem, zk, cnt_succ, sum_add_distrib, ← sum_div, pow_succ]
  ring

variable {N : ℕ}

theorem ev_zk_sq_le {T k m : ℕ} (hk : k < m) (h : T + m ≤ N) :
    ev N (fun s => zk s T k ^ 2) ≤ 4 * (T * (T + m ^ 2)) / 2 ^ k := by
  have horth : ∀ t t', t < T → t' < T → t + 1 ≤ t' →
      ev N (fun s => (tT s k t * sg s (t + k)) * (tT s k t' * sg s (t' + k))) = 0 := by
    intro t t' _ ht' htt'
    have e : ∀ s, (tT s k t * sg s (t + k)) * (tT s k t' * sg s (t' + k)) =
        (tT s k t * sg s (t + k) * tT s k t') * sg s (t' + k) := fun s => by ring
    rw [ev_congr e]
    refine ev_fresh_sg (by omega) _ fun s s' hs => ?_
    rw [show tT s k t = tT s' k t from past_tT (by omega : t + k ≤ t' + k) s s' hs,
      show tT s k t' = tT s' k t' from past_tT le_rfl s s' hs, sg, sg, hs (t + k) (by omega)]
  have h1 := ev_sq_sum_le (N := N) 1 T (fun t s => tT s k t * sg s (t + k)) horth
  have h2 : ∀ t ∈ range T, ev N (fun s => (tT s k t * sg s (t + k)) ^ 2) ≤
      2 * (T + m ^ 2) / 2 ^ k := fun t ht => by
    rw [mem_range] at ht
    rw [ev_congr fun s => by rw [mul_pow, sg_sq, mul_one]]
    refine (ev_tT_sq_le (by omega)).trans ?_
    gcongr
  calc ev N (fun s => zk s T k ^ 2) ≤ (2 : ℝ) * ((1 : ℕ) : ℝ) * ∑ t ∈ range T,
        ev N (fun s => (tT s k t * sg s (t + k)) ^ 2) := h1
    _ ≤ (2 : ℝ) * ((1 : ℕ) : ℝ) * ∑ t ∈ range T, 2 * ((T : ℝ) + (m : ℝ) ^ 2) / 2 ^ k := by
        gcongr with t ht; exact h2 t ht
    _ = 4 * (T * (T + m ^ 2)) / 2 ^ k := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

theorem sqrt_ev_rem_le {T m : ℕ} (h : T + m ≤ N) :
    ∀ k ≤ m, √(ev N (fun s => rem s T k ^ 2)) ≤ 4 * √(4 * (T * (T + m ^ 2))) / √(2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [rem_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ev_const,
      Real.sqrt_zero]
    positivity
  | succ k ih =>
    intro hk
    have hR := ih (by omega)
    have hZ : √(ev N (fun s => zk s T k ^ 2)) ≤ √(4 * (T * (T + m ^ 2))) / √(2 ^ k) := by
      rw [← Real.sqrt_div' _ (by positivity)]
      exact Real.sqrt_le_sqrt (ev_zk_sq_le (by omega) h)
    have e : ev N (fun s => rem s T (k + 1) ^ 2) =
        ev N (fun s => (rem s T k / 2 + zk s T k / 2) ^ 2) := ev_congr fun s => by rw [rem_succ]
    rw [e]
    refine (sqrt_ev_add_sq_le _ _).trans ?_
    have hd : ∀ F : (ℕ → ℤˣ) → ℝ, √(ev N (fun s => (F s / 2) ^ 2)) = √(ev N (fun s => F s ^ 2)) / 2 :=
      fun F => by
        rw [ev_congr fun s => by rw [div_pow], ev_congr fun s => div_eq_inv_mul _ _, ev_mul_left,
          Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq (by norm_num)]
        ring
    rw [hd (fun s => rem s T k), hd (fun s => zk s T k)]
    set B := √(4 * (T * (T + m ^ 2)))
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hs : √((2 : ℝ) ^ (k + 1)) = √2 * √(2 ^ k) := by
      rw [pow_succ, Real.sqrt_mul (by positivity), mul_comm]
    have h2 : √(2 : ℝ) ≤ 1.6 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hρ : 0 < √((2 : ℝ) ^ k) := Real.sqrt_pos.2 (by positivity)
    have h2pos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    rw [hs]
    calc √(ev N (fun s => rem s T k ^ 2)) / 2 + √(ev N (fun s => zk s T k ^ 2)) / 2
        ≤ 4 * B / √(2 ^ k) / 2 + B / √(2 ^ k) / 2 := by gcongr
      _ = 2.5 * B / √(2 ^ k) := by ring
      _ ≤ 4 * B / (√2 * √(2 ^ k)) := by
        rw [div_le_div_iff₀ hρ (mul_pos h2pos hρ)]
        nlinarith [mul_nonneg hB hρ.le]

end Length

open Length in
/-- The number of matching pairs among the first `T` words concentrates:
`E |L - T(T-1)/2^{m+1}| ≤ 8 √(T (T + m²) / 2^m)`, for `T + m ≤ N`. -/
theorem ev_abs_sum_cnt_sub_le {N T m : ℕ} (h : T + m ≤ N) :
    ev N (fun s => |∑ t ∈ range T, cnt s m t - (T : ℝ) * (T - 1) / (2 * 2 ^ m)|) ≤
      8 * √(T * (T + m ^ 2)) / √(2 ^ m) := by
  refine (ev_abs_le_sqrt (N := N) fun s => rem s T m).trans ?_
  refine (sqrt_ev_rem_le h m le_rfl).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

end ConditionalDriftTestPower.Clocks
