/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksEst

/-!
# Explicit estimates for the clocks

The sparse estimate compares the count of times with `|T_t| = 1` with `∑ T_t²`. At positive
density the total clock estimate compares `V_t²` with the mean `2^{-ℓ} ∑_w M_{t-ℓ}(w)²` of the
lagged table.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks

open Finset

variable {N : ℕ}

namespace Est

/-- The indicator of `|x| = 1`. -/
noncomputable def one (x : ℝ) : ℝ := if |x| = 1 then 1 else 0

theorem abs_one_sub_le (s : ℕ → ℤˣ) (ℓ t : ℕ) :
    |one (tT s ℓ t) - one (lagV s ℓ t)| ≤ nearC s ℓ t := by
  by_cases h : nearC s ℓ t = 0
  · rw [tT_eq_add, nearK_eq_zero s ℓ t h, add_zero, sub_self, abs_zero]
    exact nearC_nonneg s ℓ t
  · refine le_trans ?_ (one_le_nearC s ℓ t h)
    unfold one
    split_ifs <;> norm_num

theorem abs_one_sub_sq_le (s : ℕ → ℤˣ) (ℓ t : ℕ) :
    |one (lagV s ℓ t) - lagV s ℓ t ^ 2| ≤ 2 * (lagC s ℓ t ^ 2 - lagC s ℓ t) := by
  obtain ⟨z, hz⟩ := lagV_int s ℓ t
  have hV := abs_lagV_le s ℓ t
  have hC := lagC_le_sq s ℓ t
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = -1 ∨ 2 ≤ z ∨ z ≤ -2) with h | h | h | h | h
  · simp [one, hz, h]; linarith
  · simp [one, hz, h]; linarith
  · simp [one, hz, h]; linarith
  · have h2 : (2 : ℝ) ≤ z := by exact_mod_cast h
    rw [hz] at hV ⊢
    rw [abs_of_nonneg (by linarith)] at hV
    have : one (z : ℝ) = 0 := by
      unfold one; rw [abs_of_nonneg (by linarith), ite_eq_right (by intro h'; linarith)]
    rw [this, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · have h2 : (z : ℝ) ≤ -2 := by exact_mod_cast h
    rw [hz] at hV ⊢
    rw [abs_of_neg (by linarith)] at hV
    have : one (z : ℝ) = 0 := by
      unfold one; rw [abs_of_neg (by linarith), ite_eq_right (by intro h'; linarith)]
    rw [this, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith

theorem abs_one_tT_sub_le (s : ℕ → ℤˣ) (ℓ t : ℕ) :
    |one (tT s ℓ t) - tT s ℓ t ^ 2| ≤ nearC s ℓ t + 2 * (lagC s ℓ t ^ 2 - lagC s ℓ t) +
      |tT s ℓ t ^ 2 - lagV s ℓ t ^ 2| := by
  have h1 := abs_one_sub_le s ℓ t
  have h2 := abs_one_sub_sq_le s ℓ t
  have e : one (tT s ℓ t) - tT s ℓ t ^ 2 = (one (tT s ℓ t) - one (lagV s ℓ t)) +
      (one (lagV s ℓ t) - lagV s ℓ t ^ 2) - (tT s ℓ t ^ 2 - lagV s ℓ t ^ 2) := by ring
  rw [e]
  have g1 := abs_add_le (one (tT s ℓ t) - one (lagV s ℓ t)) (one (lagV s ℓ t) - lagV s ℓ t ^ 2)
  have g2 := abs_sub (one (tT s ℓ t) - one (lagV s ℓ t) + (one (lagV s ℓ t) - lagV s ℓ t ^ 2))
    (tT s ℓ t ^ 2 - lagV s ℓ t ^ 2)
  linarith

theorem sum_range_sub_le (T ℓ : ℕ) :
    |∑ t ∈ range T, ((t - ℓ : ℕ) : ℝ) - (T : ℝ) * (T - 1) / 2| ≤ T * ℓ := by
  rw [← Length.sum_range_id_real, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ t ∈ range T, |((t - ℓ : ℕ) : ℝ) - t| ≤ ℓ := fun t _ => by
    rcases le_total ℓ t with h | h
    · rw [Nat.cast_sub h]; simp
    · rw [Nat.sub_eq_zero_of_le h]
      simp only [Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
      exact_mod_cast h
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

end Est

open Est

/-- Sparse channel: the number of steps with `|T_t| = 1` is close in mean to `∑ T_t²`, for
`T ≤ n` and `n + ℓ ≤ N`. -/
theorem ev_sparse_chan_le {ℓ n T : ℕ} (hT : T ≤ n) (h : n + ℓ ≤ N) :
    ev N (fun s => |∑ t ∈ range T, (if |tT s ℓ t| = 1 then (1 : ℝ) else 0) -
      ∑ t ∈ range T, tT s ℓ t ^ 2|) ≤
      n * (ℓ / 2 ^ ℓ + 2 * ((n : ℝ) ^ 2 / (2 ^ ℓ) ^ 2) +
        (2 * (ℓ * √n / 2 ^ ℓ) + (ℓ : ℝ) ^ 2 / 2 ^ ℓ)) := by
  have hpt : ∀ s, |∑ t ∈ range T, (if |tT s ℓ t| = 1 then (1 : ℝ) else 0) -
      ∑ t ∈ range T, tT s ℓ t ^ 2| ≤ ∑ t ∈ range T, (nearC s ℓ t +
        2 * (lagC s ℓ t ^ 2 - lagC s ℓ t) + |tT s ℓ t ^ 2 - lagV s ℓ t ^ 2|) := fun s => by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => abs_one_tT_sub_le s ℓ t)
  refine (ev_mono hpt).trans ?_
  rw [ev_sum]
  have hterm : ∀ t ∈ range T, ev N (fun s => nearC s ℓ t +
      2 * (lagC s ℓ t ^ 2 - lagC s ℓ t) + |tT s ℓ t ^ 2 - lagV s ℓ t ^ 2|) ≤
      ℓ / 2 ^ ℓ + 2 * ((n : ℝ) ^ 2 / (2 ^ ℓ) ^ 2) +
        (2 * (ℓ * √n / 2 ^ ℓ) + (ℓ : ℝ) ^ 2 / 2 ^ ℓ) := fun t ht => by
    rw [mem_range] at ht
    rw [ev_add, ev_add, ev_mul_left]
    have htn : t ≤ n := by omega
    have h1 := ev_abs_tT_sq_sub_le (N := N) (ℓ := ℓ) (t := t) (n := n) (by omega) htn
    have h2 := ev_lagC_sq_sub_le (N := N) (ℓ := ℓ) (t := t) (by omega)
    have h3 := ev_nearC_le (N := N) (ℓ := ℓ) (t := t) (by omega)
    have h4 : (t : ℝ) ^ 2 / (2 ^ ℓ) ^ 2 ≤ (n : ℝ) ^ 2 / (2 ^ ℓ) ^ 2 := by
      have : (t : ℝ) ≤ n := by exact_mod_cast htn
      gcongr
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hTn : (T : ℝ) ≤ n := by exact_mod_cast hT
  have hnn : 0 ≤ ℓ / 2 ^ ℓ + 2 * ((n : ℝ) ^ 2 / (2 ^ ℓ) ^ 2) +
      (2 * (ℓ * √n / 2 ^ ℓ) + (ℓ : ℝ) ^ 2 / 2 ^ ℓ) := by positivity
  nlinarith

namespace Est

/-- The centred lagged square `V_t² - 2^{-ℓ} ∑_w M_{t-ℓ}(w)²`. -/
noncomputable def yc (s : ℕ → ℤˣ) (ℓ t : ℕ) : ℝ := lagV s ℓ t ^ 2 - sqSum s ℓ (t - ℓ) / 2 ^ ℓ

theorem past_yc (ℓ t : ℕ) : Past (t + ℓ) (fun s => yc s ℓ t) := fun s s' h => by
  simp only [yc]
  rw [show lagV s ℓ t = lagV s' ℓ t from past_lagV ℓ t s s' h,
    show sqSum s ℓ (t - ℓ) = sqSum s' ℓ (t - ℓ) from past_sqSum (L := t - ℓ) (by omega) s s' h]

theorem ev_yc_sq_le {ℓ t n : ℕ} (h : t + ℓ ≤ N) (htn : t ≤ n) :
    ev N (fun s => yc s ℓ t ^ 2) ≤ 4 * ((n + 12 * n * (n + ℓ ^ 2) / 2 ^ ℓ) / 2 ^ ℓ) := by
  have h1 : ∀ s, yc s ℓ t ^ 2 ≤ 2 * lagV s ℓ t ^ 4 + 2 * (sqSum s ℓ (t - ℓ) / 2 ^ ℓ) ^ 2 :=
    fun s => by
      unfold yc
      nlinarith [sq_nonneg (lagV s ℓ t ^ 2 + sqSum s ℓ (t - ℓ) / 2 ^ ℓ)]
  refine (ev_mono h1).trans ?_
  rw [ev_add, ev_mul_left, ev_mul_left]
  have h2 := ev_sqSum_div_sq_le (N := N) (ℓ := ℓ) (t := t) h
  have h3 := ev_lagV_four_le (N := N) (ℓ := ℓ) (t := t) h
  have h4 : (t + 12 * t * (t + ℓ ^ 2) / 2 ^ ℓ) / 2 ^ ℓ ≤
      ((n : ℝ) + 12 * n * (n + ℓ ^ 2) / 2 ^ ℓ) / 2 ^ ℓ := by
    have : (t : ℝ) ≤ n := by exact_mod_cast htn
    gcongr
  linarith

theorem ev_sqSum_sub_abs_le {ℓ t n : ℕ} (h : t + ℓ ≤ N) (htn : t ≤ n) :
    ev N (fun s => |sqSum s ℓ (t - ℓ) - ((t - ℓ : ℕ) : ℝ)|) ≤
      √(8 * (n * (2 * (n + ℓ ^ 2) / 2 ^ ℓ))) := by
  refine (ev_abs_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
  refine (ev_sqSum_sub_sq_le (by omega)).trans ?_
  have h1 := sum_ev_tT_sq_le (N := N) (ℓ := ℓ) (T := t - ℓ) (by omega)
  have h2 : ((t - ℓ : ℕ) : ℝ) * (2 * ((t - ℓ : ℕ) + ℓ ^ 2) / 2 ^ ℓ) ≤
      n * (2 * (n + ℓ ^ 2) / 2 ^ ℓ) := by
    have : ((t - ℓ : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le t ℓ).trans htn
    gcongr
  linarith

end Est

/-- Total clock at positive density: `∑_{t<T} T_t²` is close in mean to `T(T-1)/(2D)`, for
`T ≤ n` and `n + ℓ ≤ N`. -/
theorem ev_dense_total_le {ℓ n T : ℕ} (hT : T ≤ n) (h : n + ℓ ≤ N) :
    ev N (fun s => |∑ t ∈ range T, tT s ℓ t ^ 2 - (T : ℝ) * (T - 1) / (2 * 2 ^ ℓ)|) ≤
      n * (2 * (ℓ * √n / 2 ^ ℓ) + (ℓ : ℝ) ^ 2 / 2 ^ ℓ) +
        √(2 * ℓ * (n * (4 * ((n + 12 * n * (n + ℓ ^ 2) / 2 ^ ℓ) / 2 ^ ℓ)))) +
        n * √(8 * (n * (2 * (n + ℓ ^ 2) / 2 ^ ℓ))) / 2 ^ ℓ + n * ℓ / 2 ^ ℓ := by
  have hD : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hpt : ∀ s, |∑ t ∈ range T, tT s ℓ t ^ 2 - (T : ℝ) * (T - 1) / (2 * 2 ^ ℓ)| ≤
      ∑ t ∈ range T, |tT s ℓ t ^ 2 - lagV s ℓ t ^ 2| + |∑ t ∈ range T, yc s ℓ t| +
        ∑ t ∈ range T, |sqSum s ℓ (t - ℓ) - ((t - ℓ : ℕ) : ℝ)| / 2 ^ ℓ + T * ℓ / 2 ^ ℓ :=
    fun s => by
      have e : ∑ t ∈ range T, tT s ℓ t ^ 2 - (T : ℝ) * (T - 1) / (2 * 2 ^ ℓ) =
          ∑ t ∈ range T, (tT s ℓ t ^ 2 - lagV s ℓ t ^ 2) + ∑ t ∈ range T, yc s ℓ t +
          ∑ t ∈ range T, (sqSum s ℓ (t - ℓ) - ((t - ℓ : ℕ) : ℝ)) / 2 ^ ℓ +
          (∑ t ∈ range T, ((t - ℓ : ℕ) : ℝ) - (T : ℝ) * (T - 1) / 2) / 2 ^ ℓ := by
        simp only [yc, ← sum_div, sum_sub_distrib]
        field_simp
        ring
      rw [e]
      have g1 := abs_sum_le_sum_abs (fun t => tT s ℓ t ^ 2 - lagV s ℓ t ^ 2) (range T)
      have g2 := abs_sum_le_sum_abs
        (fun t => (sqSum s ℓ (t - ℓ) - ((t - ℓ : ℕ) : ℝ)) / 2 ^ ℓ) (range T)
      simp only [abs_div, abs_of_pos hD] at g2
      have g3 : |(∑ t ∈ range T, ((t - ℓ : ℕ) : ℝ) - (T : ℝ) * (T - 1) / 2) / 2 ^ ℓ| ≤
          T * ℓ / 2 ^ ℓ := by
        rw [abs_div, abs_of_pos hD]
        exact div_le_div_of_nonneg_right (sum_range_sub_le T ℓ) hD.le
      have a1 := abs_add_le (∑ t ∈ range T, (tT s ℓ t ^ 2 - lagV s ℓ t ^ 2))
        (∑ t ∈ range T, yc s ℓ t)
      have a2 := abs_add_le (∑ t ∈ range T, (tT s ℓ t ^ 2 - lagV s ℓ t ^ 2) +
        ∑ t ∈ range T, yc s ℓ t)
        (∑ t ∈ range T, (sqSum s ℓ (t - ℓ) - ((t - ℓ : ℕ) : ℝ)) / 2 ^ ℓ)
      have a3 := abs_add_le (∑ t ∈ range T, (tT s ℓ t ^ 2 - lagV s ℓ t ^ 2) +
        ∑ t ∈ range T, yc s ℓ t +
        ∑ t ∈ range T, (sqSum s ℓ (t - ℓ) - ((t - ℓ : ℕ) : ℝ)) / 2 ^ ℓ)
        ((∑ t ∈ range T, ((t - ℓ : ℕ) : ℝ) - (T : ℝ) * (T - 1) / 2) / 2 ^ ℓ)
      linarith
  refine (ev_mono hpt).trans ?_
  rw [ev_add, ev_add, ev_add, ev_sum, ev_sum, ev_const]
  have hTn : (T : ℝ) ≤ n := by exact_mod_cast hT
  -- the near terms
  have hA : ∑ t ∈ range T, ev N (fun s => |tT s ℓ t ^ 2 - lagV s ℓ t ^ 2|) ≤
      n * (2 * (ℓ * √n / 2 ^ ℓ) + (ℓ : ℝ) ^ 2 / 2 ^ ℓ) := by
    have := sum_le_sum fun t (ht : t ∈ range T) =>
      ev_abs_tT_sq_sub_le (N := N) (ℓ := ℓ) (t := t) (n := n) (by simp at ht; omega)
        (by simp at ht; omega)
    rw [sum_const, card_range, nsmul_eq_mul] at this
    refine this.trans ?_
    gcongr
  -- the centred lagged squares
  have hB : ev N (fun s => |∑ t ∈ range T, yc s ℓ t|) ≤
      √(2 * ℓ * (n * (4 * ((n + 12 * n * (n + ℓ ^ 2) / 2 ^ ℓ) / 2 ^ ℓ)))) := by
    refine (ev_abs_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
    have horth : ∀ t t', t < T → t' < T → t + ℓ ≤ t' →
        ev N (fun s => yc s ℓ t * yc s ℓ t') = 0 := fun t t' _ ht' htt' =>
      ev_lagV_sq_cond (by omega) _ ((past_yc ℓ t).mono htt')
    refine (ev_sq_sum_le ℓ T _ horth).trans ?_
    have := sum_le_sum fun t (ht : t ∈ range T) =>
      ev_yc_sq_le (N := N) (ℓ := ℓ) (t := t) (n := n) (by simp at ht; omega)
        (by simp at ht; omega)
    rw [sum_const, card_range, nsmul_eq_mul] at this
    have hnn : (0 : ℝ) ≤ 4 * ((n + 12 * n * (n + ℓ ^ 2) / 2 ^ ℓ) / 2 ^ ℓ) := by positivity
    calc 2 * (ℓ : ℝ) * ∑ t ∈ range T, ev N (fun s => yc s ℓ t ^ 2)
        ≤ 2 * ℓ * (T * (4 * ((n + 12 * n * (n + ℓ ^ 2) / 2 ^ ℓ) / 2 ^ ℓ))) := by gcongr
      _ ≤ _ := by gcongr
  -- the table means
  have hC : ∑ t ∈ range T, ev N (fun s => |sqSum s ℓ (t - ℓ) - ((t - ℓ : ℕ) : ℝ)| / 2 ^ ℓ) ≤
      n * √(8 * (n * (2 * (n + ℓ ^ 2) / 2 ^ ℓ))) / 2 ^ ℓ := by
    have h1 : ∀ t ∈ range T,
        ev N (fun s => |sqSum s ℓ (t - ℓ) - ((t - ℓ : ℕ) : ℝ)| / 2 ^ ℓ) ≤
        √(8 * (n * (2 * (n + ℓ ^ 2) / 2 ^ ℓ))) / 2 ^ ℓ := fun t ht => by
      rw [ev_congr fun s => div_eq_inv_mul _ _, ev_mul_left, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        (ev_sqSum_sub_abs_le (N := N) (ℓ := ℓ) (t := t) (n := n) (by simp at ht; omega)
          (by simp at ht; omega)) (by positivity)
    have := sum_le_sum h1
    rw [sum_const, card_range, nsmul_eq_mul] at this
    exact this.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right hTn (by positivity))
      (by ring))
  have hT' : (T : ℝ) * ℓ / 2 ^ ℓ ≤ n * ℓ / 2 ^ ℓ := by gcongr
  linarith

end ConditionalDriftTestPower.Clocks
