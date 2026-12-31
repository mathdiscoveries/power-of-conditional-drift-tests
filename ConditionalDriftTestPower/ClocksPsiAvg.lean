/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksMoments

/-!
# Averages of a function over the visit table

For a function `f` the average `av s ℓ L f = 2^{-ℓ} ∑_w f(M_L(w))` is the conditional mean of
`f(V_t)` given the positions before `t`, with `L = t - ℓ`. Sums of the centred terms are small.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks.Psi

open Finset

/-- The average of `f` over the entries of the table. -/
noncomputable def av (s : ℕ → ℤˣ) (ℓ L : ℕ) (f : ℝ → ℝ) : ℝ := (∑ w, f (tab s ℓ L w)) / 2 ^ ℓ

theorem av_succ (s : ℕ → ℤˣ) (ℓ L : ℕ) (f : ℝ → ℝ) :
    av s ℓ (L + 1) f = av s ℓ L f + (f (tT s ℓ L + sg s (L + ℓ)) - f (tT s ℓ L)) / 2 ^ ℓ := by
  rw [av, sum_tab_succ, add_div, av]

theorem av_const (s : ℕ → ℤˣ) (ℓ L : ℕ) (c : ℝ) : av s ℓ L (fun _ => c) = c := by
  simp only [av, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_units_int,
    nsmul_eq_mul]
  push_cast
  field_simp

theorem av_mono (s : ℕ → ℤˣ) (ℓ L : ℕ) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    av s ℓ L f ≤ av s ℓ L g := by
  unfold av
  gcongr with w
  exact h _

theorem av_mem (s : ℕ → ℤˣ) (ℓ L : ℕ) {f : ℝ → ℝ} {a b : ℝ} (h : ∀ x, a ≤ f x ∧ f x ≤ b) :
    a ≤ av s ℓ L f ∧ av s ℓ L f ≤ b := by
  constructor
  · simpa only [av_const] using av_mono s ℓ L (f := fun _ => a) fun x => (h x).1
  · simpa only [av_const] using av_mono s ℓ L (g := fun _ => b) fun x => (h x).2

theorem past_av_lag (ℓ t : ℕ) (f : ℝ → ℝ) : Past t (fun s => av s ℓ (t - ℓ) f) := fun s s' h => by
  simp only [av]
  congr 1
  exact sum_congr rfl fun w _ => congrArg f (past_tab_lag ℓ t w s s' h)

variable {N : ℕ}

/-- Given the positions before `t`, the mean of `f(V_t)` is the average of `f` over the lagged
table, for `t + ℓ ≤ N`. -/
theorem ev_lagV_cond {ℓ t : ℕ} (h : t + ℓ ≤ N) (f : ℝ → ℝ) (F : (ℕ → ℤˣ) → ℝ) (hF : Past t F) :
    ev N (fun s => F s * (f (lagV s ℓ t) - av s ℓ (t - ℓ) f)) = 0 := by
  have h1 := ev_word (N := N) h (fun s w => F s * f (tab s ℓ (t - ℓ) w)) fun w s s' hs => by
    have e := past_tab_lag ℓ t w s s' hs
    beta_reduce at e ⊢
    rw [hF s s' hs, e]
  have h2 : ∀ s, F s * (f (lagV s ℓ t) - av s ℓ (t - ℓ) f) =
      F s * f (tab s ℓ (t - ℓ) (word s t ℓ)) - (∑ w, F s * f (tab s ℓ (t - ℓ) w)) / 2 ^ ℓ :=
    fun s => by rw [lagV_eq_tab, av, ← mul_sum]; ring
  rw [ev_congr h2, ev_sub, h1, sub_self]

/-- If the centred terms are at most `C` in absolute value, the mean absolute value of their sum
over `t < T` is at most `√(2 ℓ T C²)`, for `T + ℓ ≤ N`. -/
theorem ev_abs_centred_le {ℓ T : ℕ} (hT : T + ℓ ≤ N) (f : ℝ → ℝ) {C : ℝ}
    (hC : ∀ s t, |f (lagV s ℓ t) - av s ℓ (t - ℓ) f| ≤ C) :
    ev N (fun s => |∑ t ∈ range T, (f (lagV s ℓ t) - av s ℓ (t - ℓ) f)|) ≤
      √(2 * ℓ * (T * C ^ 2)) := by
  refine (ev_abs_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
  refine (ev_sq_sum_le ℓ T (fun t s => f (lagV s ℓ t) - av s ℓ (t - ℓ) f) ?_).trans ?_
  · intro t t' _ ht' htt
    refine ev_lagV_cond (by omega) f _ fun s s' hs => ?_
    have e1 := (past_lagV ℓ t).mono htt s s' hs
    have e2 := (past_av_lag ℓ t f).mono (show t ≤ t' by omega) s s' hs
    beta_reduce at e1 e2 ⊢
    rw [e1, e2]
  · gcongr
    calc _ ≤ ∑ _t ∈ range T, C ^ 2 := sum_le_sum fun t _ => by
          rw [← ev_const (N := N) (C ^ 2)]
          exact ev_mono fun s => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hC s t) 2
      _ = _ := by simp

/-- Replacing `T_t` by `V_t` costs at most `C ℓ / 2^ℓ` when `f` oscillates by at most `C`. -/
theorem ev_near_le {ℓ t : ℕ} (h : t + ℓ ≤ N) (f : ℝ → ℝ) {C : ℝ} (hC : ∀ x y, |f x - f y| ≤ C) :
    ev N (fun s => |f (tT s ℓ t) - f (lagV s ℓ t)|) ≤ C * (ℓ / 2 ^ ℓ) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  calc _ ≤ ev N (fun s => C * nearC s ℓ t) := ev_mono fun s => by
        by_cases h0 : nearC s ℓ t = 0
        · rw [tT_eq_add, nearK_eq_zero s ℓ t h0, h0]
          simp
        · exact (hC _ _).trans (le_mul_of_one_le_right hC0 (one_le_nearC s ℓ t h0))
    _ ≤ _ := by
        rw [ev_mul_left]
        exact mul_le_mul_of_nonneg_left (ev_nearC_le h) hC0

/-- The lagged and the current average differ by at most `C ℓ / 2^ℓ`. -/
theorem abs_av_lag_sub_le (s : ℕ → ℤˣ) (ℓ t : ℕ) (f : ℝ → ℝ) {C : ℝ}
    (hC : ∀ x y, |f x - f y| ≤ C) :
    |av s ℓ (t - ℓ) f - av s ℓ t f| ≤ C * (ℓ / 2 ^ ℓ) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have h : ∀ k L, |av s ℓ L f - av s ℓ (L + k) f| ≤ C * (k / 2 ^ ℓ) := by
    intro k L
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : |av s ℓ (L + k) f - av s ℓ (L + (k + 1)) f| ≤ C / 2 ^ ℓ := by
        rw [← add_assoc, av_succ, sub_add_cancel_left, abs_neg, abs_div,
          abs_of_pos (show (0 : ℝ) < 2 ^ ℓ by positivity)]
        gcongr
        exact hC _ _
      calc _ ≤ _ := abs_sub_le _ (av s ℓ (L + k) f) _
        _ ≤ C * (k / 2 ^ ℓ) + C / 2 ^ ℓ := add_le_add ih h1
        _ = _ := by push_cast; ring
  have h2 := h (t - (t - ℓ)) (t - ℓ)
  rw [Nat.add_sub_cancel' (Nat.sub_le t ℓ)] at h2
  refine h2.trans ?_
  gcongr
  omega

end ConditionalDriftTestPower.Clocks.Psi
