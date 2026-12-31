/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksLength

/-!
# Explicit estimates for the visit counts

Bounds, explicit in `ℓ`, `n` and `D = 2^ℓ`, for the moments of the visit counts and for the mean
distance of the total prefix clock from the expected number `T(T-1)/(2D)` of matching pairs. The
record has `n` steps and `N ≥ n + ℓ` fair signs.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks

open Finset

variable {N : ℕ}

namespace Est

theorem abs_tT_sq_sub_le (s : ℕ → ℤˣ) (ℓ t : ℕ) :
    |tT s ℓ t ^ 2 - lagV s ℓ t ^ 2| ≤ 2 * (|lagV s ℓ t| * nearC s ℓ t) + ℓ * nearC s ℓ t := by
  rw [tT_eq_add]
  have hK := abs_nearK_le s ℓ t
  have hC := nearC_le s ℓ t
  have hC0 := nearC_nonneg s ℓ t
  have e : (lagV s ℓ t + nearK s ℓ t) ^ 2 - lagV s ℓ t ^ 2 =
      2 * (lagV s ℓ t * nearK s ℓ t) + nearK s ℓ t ^ 2 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_two, abs_sq]
  have h1 : |lagV s ℓ t| * |nearK s ℓ t| ≤ |lagV s ℓ t| * nearC s ℓ t :=
    mul_le_mul_of_nonneg_left hK (abs_nonneg _)
  have h2 : nearK s ℓ t ^ 2 ≤ ℓ * nearC s ℓ t := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (nearK s ℓ t)]
  linarith

theorem ev_nearC_sq_le {ℓ t : ℕ} (h : t + ℓ ≤ N) :
    ev N (fun s => nearC s ℓ t ^ 2) ≤ (ℓ : ℝ) ^ 2 / 2 ^ ℓ := by
  have h1 : ∀ s, nearC s ℓ t ^ 2 ≤ ℓ * nearC s ℓ t := fun s => by
    have := nearC_le s ℓ t
    have := nearC_nonneg s ℓ t
    nlinarith
  refine (ev_mono h1).trans ?_
  rw [ev_mul_left]
  calc (ℓ : ℝ) * ev N (fun s => nearC s ℓ t) ≤ ℓ * (ℓ / 2 ^ ℓ) := by
        gcongr; exact ev_nearC_le h
    _ = _ := by ring

theorem ev_lagV_mul_nearC_le {ℓ t n : ℕ} (h : t + ℓ ≤ N) (htn : t ≤ n) :
    ev N (fun s => |lagV s ℓ t| * nearC s ℓ t) ≤ ℓ * √n / 2 ^ ℓ := by
  refine (ev_mul_le _ _).trans ?_
  simp only [sq_abs]
  rw [ev_lagV_sq h]
  have hD : (0 : ℝ) < 2 ^ ℓ := by positivity
  have h1 : √(((t - ℓ : ℕ) : ℝ) / 2 ^ ℓ) ≤ √n / √(2 ^ ℓ) := by
    rw [← Real.sqrt_div' _ hD.le]
    gcongr
    exact_mod_cast (Nat.sub_le t ℓ).trans htn
  have h2 : √(ev N (fun s => nearC s ℓ t ^ 2)) ≤ ℓ / √(2 ^ ℓ) := by
    rw [show (ℓ : ℝ) / √(2 ^ ℓ) = √((ℓ : ℝ) ^ 2 / 2 ^ ℓ) by
      rw [Real.sqrt_div' _ hD.le, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (ev_nearC_sq_le h)
  calc √(((t - ℓ : ℕ) : ℝ) / 2 ^ ℓ) * √(ev N (fun s => nearC s ℓ t ^ 2))
      ≤ √n / √(2 ^ ℓ) * (ℓ / √(2 ^ ℓ)) := by gcongr
    _ = ℓ * √n / 2 ^ ℓ := by
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hD.le]
      ring

theorem ev_abs_tT_sq_sub_le {ℓ t n : ℕ} (h : t + ℓ ≤ N) (htn : t ≤ n) :
    ev N (fun s => |tT s ℓ t ^ 2 - lagV s ℓ t ^ 2|) ≤
      2 * (ℓ * √n / 2 ^ ℓ) + (ℓ : ℝ) ^ 2 / 2 ^ ℓ := by
  refine (ev_mono fun s => abs_tT_sq_sub_le s ℓ t).trans ?_
  rw [ev_add, ev_mul_left, ev_mul_left]
  have h1 := ev_lagV_mul_nearC_le h htn
  have h2 := ev_nearC_le h
  calc 2 * ev N (fun s => |lagV s ℓ t| * nearC s ℓ t) + ℓ * ev N (fun s => nearC s ℓ t)
      ≤ 2 * (ℓ * √n / 2 ^ ℓ) + ℓ * (ℓ / 2 ^ ℓ) := by gcongr
    _ = _ := by ring

end Est

open Est

/-- `∑_{t<n} E T_t⁴`, for `n + ℓ ≤ N`. -/
theorem sum_ev_tT_four_le {ℓ n : ℕ} (h : n + ℓ ≤ N) :
    ∑ t ∈ range n, ev N (fun s => tT s ℓ t ^ 4) ≤
      n * (8 * ((n + 12 * n * (n + ℓ ^ 2) / 2 ^ ℓ) / 2 ^ ℓ) + 8 * ℓ ^ 4 / 2 ^ ℓ) := by
  have : ∀ t ∈ range n, ev N (fun s => tT s ℓ t ^ 4) ≤
      8 * ((n + 12 * n * (n + ℓ ^ 2) / 2 ^ ℓ) / 2 ^ ℓ) + 8 * ℓ ^ 4 / 2 ^ ℓ := fun t ht => by
    rw [mem_range] at ht
    refine (ev_tT_four_le (by omega)).trans ?_
    have : (t : ℝ) ≤ n := by exact_mod_cast ht.le
    gcongr
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

/-- `∑_{t<T} E T_t² ≤ T · 2 (T + ℓ²) / 2^ℓ`, for `T + ℓ ≤ N`. -/
theorem sum_ev_tT_sq_le {ℓ T : ℕ} (h : T + ℓ ≤ N) :
    ∑ t ∈ range T, ev N (fun s => tT s ℓ t ^ 2) ≤ T * (2 * (T + ℓ ^ 2) / 2 ^ ℓ) := by
  have : ∀ t ∈ range T, ev N (fun s => tT s ℓ t ^ 2) ≤ 2 * (T + ℓ ^ 2) / 2 ^ ℓ := fun t ht => by
    rw [mem_range] at ht
    refine (ev_tT_sq_le (by omega)).trans ?_
    have : (t : ℝ) ≤ T := by exact_mod_cast ht.le
    gcongr
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

/-- `∑_{t<n} E |T_t| ≤ n √(2 (n + ℓ²) / 2^ℓ)`, for `n + ℓ ≤ N`. -/
theorem sum_ev_abs_tT_le {ℓ n : ℕ} (h : n + ℓ ≤ N) :
    ∑ t ∈ range n, ev N (fun s => |tT s ℓ t|) ≤ n * √(2 * (n + ℓ ^ 2) / 2 ^ ℓ) := by
  have : ∀ t ∈ range n, ev N (fun s => |tT s ℓ t|) ≤ √(2 * (n + ℓ ^ 2) / 2 ^ ℓ) := fun t ht => by
    rw [mem_range] at ht
    refine (ev_abs_le_sqrt _).trans (Real.sqrt_le_sqrt ((ev_tT_sq_le (by omega)).trans ?_))
    have : (t : ℝ) ≤ n := by exact_mod_cast ht.le
    gcongr
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

/-- Sparse total clock: `∑_{t<T} T_t²` is close in mean to `T(T-1)/(2D)`, for `T ≤ n`,
`n + ℓ ≤ N`. -/
theorem ev_sparse_total_le {ℓ n T : ℕ} (hT : T ≤ n) (h : n + ℓ ≤ N) :
    ev N (fun s => |∑ t ∈ range T, tT s ℓ t ^ 2 - (T : ℝ) * (T - 1) / (2 * 2 ^ ℓ)|) ≤
      n * (2 * (ℓ * √n / 2 ^ ℓ) + (ℓ : ℝ) ^ 2 / 2 ^ ℓ + (n : ℝ) ^ 2 / (2 ^ ℓ) ^ 2 + ℓ / 2 ^ ℓ) +
        8 * √(n * (n + ℓ ^ 2)) / √(2 ^ ℓ) := by
  have hpt : ∀ s, |∑ t ∈ range T, tT s ℓ t ^ 2 - (T : ℝ) * (T - 1) / (2 * 2 ^ ℓ)| ≤
      ∑ t ∈ range T, (|tT s ℓ t ^ 2 - lagV s ℓ t ^ 2| + (lagC s ℓ t ^ 2 - lagC s ℓ t) +
        nearC s ℓ t) + |∑ t ∈ range T, cnt s ℓ t - (T : ℝ) * (T - 1) / (2 * 2 ^ ℓ)| := fun s => by
    have e : ∑ t ∈ range T, tT s ℓ t ^ 2 - (T : ℝ) * (T - 1) / (2 * 2 ^ ℓ) =
        ∑ t ∈ range T, (tT s ℓ t ^ 2 - cnt s ℓ t) +
          (∑ t ∈ range T, cnt s ℓ t - (T : ℝ) * (T - 1) / (2 * 2 ^ ℓ)) := by
      rw [sum_sub_distrib]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
    rw [cnt_eq_add]
    have h1 := abs_lagV_sq_sub_le s ℓ t
    have h2 := nearC_nonneg s ℓ t
    calc |tT s ℓ t ^ 2 - (lagC s ℓ t + nearC s ℓ t)| =
        |(tT s ℓ t ^ 2 - lagV s ℓ t ^ 2) + (lagV s ℓ t ^ 2 - lagC s ℓ t) - nearC s ℓ t| := by
          ring_nf
      _ ≤ |tT s ℓ t ^ 2 - lagV s ℓ t ^ 2| + |lagV s ℓ t ^ 2 - lagC s ℓ t| + |nearC s ℓ t| := by
          have g1 := abs_add_le (tT s ℓ t ^ 2 - lagV s ℓ t ^ 2) (lagV s ℓ t ^ 2 - lagC s ℓ t)
          have g2 := abs_add_le ((tT s ℓ t ^ 2 - lagV s ℓ t ^ 2) + (lagV s ℓ t ^ 2 - lagC s ℓ t))
            (-nearC s ℓ t)
          rw [abs_neg, ← sub_eq_add_neg] at g2
          linarith
      _ ≤ _ := by rw [abs_of_nonneg h2]; linarith
  refine (ev_mono hpt).trans ?_
  rw [ev_add, ev_sum]
  have hlen := ev_abs_sum_cnt_sub_le (N := N) (T := T) (m := ℓ) (by omega)
  have hlen' : 8 * √(T * (T + ℓ ^ 2)) / √(2 ^ ℓ) ≤ 8 * √(n * (n + ℓ ^ 2)) / √(2 ^ ℓ) := by
    have : (T : ℝ) ≤ n := by exact_mod_cast hT
    gcongr
  have hterm : ∀ t ∈ range T, ev N (fun s => |tT s ℓ t ^ 2 - lagV s ℓ t ^ 2| +
      (lagC s ℓ t ^ 2 - lagC s ℓ t) + nearC s ℓ t) ≤
      2 * (ℓ * √n / 2 ^ ℓ) + (ℓ : ℝ) ^ 2 / 2 ^ ℓ + (n : ℝ) ^ 2 / (2 ^ ℓ) ^ 2 + ℓ / 2 ^ ℓ :=
    fun t ht => by
      rw [mem_range] at ht
      rw [ev_add, ev_add]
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
  have hnn : 0 ≤ 2 * (ℓ * √n / 2 ^ ℓ) + (ℓ : ℝ) ^ 2 / 2 ^ ℓ + (n : ℝ) ^ 2 / (2 ^ ℓ) ^ 2 +
      ℓ / 2 ^ ℓ := by positivity
  nlinarith

end ConditionalDriftTestPower.Clocks
