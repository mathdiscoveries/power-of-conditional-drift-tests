/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksAvg

/-!
# Visit tables of fair signs

The table `M_L(w)` of signed visits to the word `w` among the first `L` words, the pair identity
`Pr(W_i = W_t) = 2^{-ℓ}` for `i < t` and `t + ℓ ≤ N`, and the second and fourth moments of the
tables.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks

open Finset

/-- The sign at position `p` as a real number. -/
def sg (s : ℕ → ℤˣ) (p : ℕ) : ℝ := ((s p : ℤ) : ℝ)

theorem sg_sq (s : ℕ → ℤˣ) (p : ℕ) : sg s p ^ 2 = 1 := units_sq _

theorem abs_sg (s : ℕ → ℤˣ) (p : ℕ) : |sg s p| = 1 := units_abs _

theorem matches_iff (s : ℕ → ℤˣ) (ℓ i t : ℕ) : Matches s ℓ i t ↔ word s i ℓ = word s t ℓ := by
  constructor
  · intro h
    funext k
    exact h k k.2
  · intro h k hk
    exact congrFun h ⟨k, hk⟩

/-- The signed table: the sum of the signs that followed the visits to `w` among the first `L`
words. -/
noncomputable def tab (s : ℕ → ℤˣ) (ℓ L : ℕ) (w : Fin ℓ → ℤˣ) : ℝ :=
  ∑ i ∈ range L, if word s i ℓ = w then sg s (i + ℓ) else 0

/-- The table read at the own word: the signed visit count `T_L`. -/
noncomputable def tT (s : ℕ → ℤˣ) (ℓ L : ℕ) : ℝ := tab s ℓ L (word s L ℓ)

theorem wordSum_eq (s : ℕ → ℤˣ) (ℓ t : ℕ) : (wordSum s ℓ t : ℝ) = tT s ℓ t := by
  simp only [wordSum, tT, tab, sg]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases h : Matches s ℓ i t
  · rw [ite_eq_left h, ite_eq_left ((matches_iff s ℓ i t).1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((matches_iff s ℓ i t).2 h')]

theorem tab_zero (s : ℕ → ℤˣ) (ℓ : ℕ) (w : Fin ℓ → ℤˣ) : tab s ℓ 0 w = 0 := by
  simp [tab]

theorem tab_succ (s : ℕ → ℤˣ) (ℓ L : ℕ) (w : Fin ℓ → ℤˣ) :
    tab s ℓ (L + 1) w = tab s ℓ L w + if word s L ℓ = w then sg s (L + ℓ) else 0 :=
  sum_range_succ _ _

/-- Updating one cell of the table. -/
theorem sum_tab_succ (f : ℝ → ℝ) (s : ℕ → ℤˣ) (ℓ L : ℕ) :
    ∑ w, f (tab s ℓ (L + 1) w) =
      ∑ w, f (tab s ℓ L w) + (f (tT s ℓ L + sg s (L + ℓ)) - f (tT s ℓ L)) := by
  classical
  have h : ∀ w, f (tab s ℓ (L + 1) w) = f (tab s ℓ L w) +
      if word s L ℓ = w then f (tT s ℓ L + sg s (L + ℓ)) - f (tT s ℓ L) else 0 := fun w => by
    rw [tab_succ]
    by_cases hw : word s L ℓ = w
    · subst hw
      simp [tT]
    · simp [hw]
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

theorem word_congr {s s' : ℕ → ℤˣ} {a ℓ b : ℕ} (h : ∀ q < b, s q = s' q) (hb : a + ℓ ≤ b) :
    word s a ℓ = word s' a ℓ := by
  funext k
  exact h _ (by have := k.2; omega)

theorem past_tab_word {L ℓ a b : ℕ} (h1 : L + ℓ ≤ b) (h2 : a + ℓ ≤ b) :
    Past b (fun s => tab s ℓ L (word s a ℓ)) := fun s s' h => by
  simp only [tab, sg]
  rw [word_congr h h2]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [word_congr h (by omega : i + ℓ ≤ b), h (i + ℓ) (by omega)]

theorem past_tab {L ℓ b : ℕ} (h1 : L + ℓ ≤ b) (w : Fin ℓ → ℤˣ) :
    Past b (fun s => tab s ℓ L w) := fun s s' h => by
  simp only [tab, sg]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [word_congr h (by omega : i + ℓ ≤ b), h (i + ℓ) (by omega)]

theorem past_tT {L ℓ b : ℕ} (h : L + ℓ ≤ b) : Past b (fun s => tT s ℓ L) :=
  past_tab_word h h

/-- The lagged table `M_{t-ℓ}` uses only the positions before `t`. -/
theorem past_tab_lag (ℓ t : ℕ) (w : Fin ℓ → ℤˣ) : Past t (fun s => tab s ℓ (t - ℓ) w) := by
  by_cases ht : ℓ ≤ t
  · exact past_tab (by omega) w
  · intro s s' _
    beta_reduce
    rw [show t - ℓ = 0 by omega, tab_zero, tab_zero]

variable {N : ℕ}

theorem ev_fresh_sg {p : ℕ} (hp : p < N) (F : (ℕ → ℤˣ) → ℝ) (hF : Past p F) :
    ev N (fun s => F s * sg s p) = 0 :=
  ev_fresh hp F hF

/-- The squared table grows by one per step on average. -/
theorem ev_sum_tab_sq (ℓ : ℕ) {L : ℕ} (hL : L + ℓ ≤ N) :
    ev N (fun s => ∑ w, tab s ℓ L w ^ 2) = L := by
  induction L with
  | zero => simp [tab_zero, ev_const]
  | succ L ih =>
    have h := fun s => sum_tab_succ (fun x => x ^ 2) s ℓ L
    rw [ev_congr h, ev_add, ih (by omega)]
    have e : ∀ s : ℕ → ℤˣ, (tT s ℓ L + sg s (L + ℓ)) ^ 2 - tT s ℓ L ^ 2 =
        2 * tT s ℓ L * sg s (L + ℓ) + 1 := fun s => by
      have := sg_sq s (L + ℓ)
      nlinarith
    rw [ev_congr e, ev_add, ev_const,
      ev_fresh_sg (by omega) (fun s => 2 * tT s ℓ L) fun s s' h' => by
        beta_reduce
        rw [show tT s ℓ L = tT s' ℓ L from past_tT le_rfl s s' h']]
    push_cast
    ring

/-- The fourth power sum of the table. -/
theorem ev_sum_tab_four (ℓ : ℕ) {L : ℕ} (hL : L + ℓ ≤ N) :
    ev N (fun s => ∑ w, tab s ℓ L w ^ 4) =
      L + 6 * ∑ i ∈ range L, ev N (fun s => tT s ℓ i ^ 2) := by
  induction L with
  | zero => simp [tab_zero, ev_const]
  | succ L ih =>
    have h := fun s => sum_tab_succ (fun x => x ^ 4) s ℓ L
    rw [ev_congr h, ev_add, ih (by omega)]
    have e : ∀ s : ℕ → ℤˣ, (tT s ℓ L + sg s (L + ℓ)) ^ 4 - tT s ℓ L ^ 4 =
        (4 * tT s ℓ L ^ 3 + 4 * tT s ℓ L) * sg s (L + ℓ) + (6 * tT s ℓ L ^ 2 + 1) := fun s => by
      have h2 := sg_sq s (L + ℓ)
      have h3 : sg s (L + ℓ) ^ 3 = sg s (L + ℓ) := by
        rw [pow_succ, h2, one_mul]
      have h4 : sg s (L + ℓ) ^ 4 = 1 := by
        rw [show 4 = 2 * 2 from rfl, pow_mul, h2, one_pow]
      ring_nf
      rw [h2, h3, h4]
      ring
    rw [ev_congr e, ev_add,
      ev_fresh_sg (by omega) (fun s => 4 * tT s ℓ L ^ 3 + 4 * tT s ℓ L) fun s s' h' => by
        beta_reduce
        rw [show tT s ℓ L = tT s' ℓ L from past_tT le_rfl s s' h'],
      ev_add, ev_mul_left, ev_const, sum_range_succ]
    push_cast
    ring

/-! ## The pair identity -/

theorem past_match {ℓ i t : ℕ} (hit : i < t) :
    Past (t + ℓ) (fun s => if Matches s ℓ i t then sg s (i + ℓ) else 0) := fun s s' h => by
  beta_reduce
  have e : Matches s ℓ i t ↔ Matches s' ℓ i t := by
    unfold Matches
    constructor
    · intro hm k hk
      rw [← h (i + k) (by omega), ← h (t + k) (by omega)]
      exact hm k hk
    · intro hm k hk
      rw [h (i + k) (by omega), h (t + k) (by omega)]
      exact hm k hk
  by_cases hm : Matches s ℓ i t
  · rw [ite_eq_left hm, ite_eq_left (e.1 hm), sg, sg, h (i + ℓ) (by omega)]
  · rw [ite_eq_right hm, ite_eq_right fun h' => hm (e.2 h')]

theorem matches_succ (s : ℕ → ℤˣ) (ℓ i t : ℕ) :
    Matches s (ℓ + 1) i t ↔ Matches s ℓ i t ∧ s (i + ℓ) = s (t + ℓ) := by
  unfold Matches
  constructor
  · intro h
    exact ⟨fun k hk => h k (by omega), h ℓ (by omega)⟩
  · rintro ⟨h1, h2⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact h1 k hk
    · exact h2

theorem ind_matches_succ (s : ℕ → ℤˣ) (ℓ i t : ℕ) :
    (if Matches s (ℓ + 1) i t then (1 : ℝ) else 0) =
      (if Matches s ℓ i t then (1 : ℝ) else 0) / 2 +
        (if Matches s ℓ i t then sg s (i + ℓ) else 0) * sg s (t + ℓ) / 2 := by
  by_cases hm : Matches s ℓ i t
  · have e : Matches s (ℓ + 1) i t ↔ s (i + ℓ) = s (t + ℓ) := by
      rw [matches_succ]; exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
    simp only [hm, ite_true]
    by_cases hs : s (i + ℓ) = s (t + ℓ)
    · rw [ite_eq_left (e.2 hs)]
      simp only [sg]
      rw [hs, ← sq, units_sq]
      norm_num
    · rw [ite_eq_right fun h => hs (e.1 h)]
      simp only [sg]
      rcases Int.units_eq_one_or (s (i + ℓ)) with h1 | h1 <;>
        rcases Int.units_eq_one_or (s (t + ℓ)) with h2 | h2 <;>
        simp_all <;> norm_num
  · have : ¬ Matches s (ℓ + 1) i t := fun h => hm ((matches_succ s ℓ i t).1 h).1
    simp [hm, this]

/-- Two words of fair signs at different positions agree with probability `2^{-ℓ}`. -/
theorem ev_match {ℓ i t : ℕ} (hit : i < t) (h : t + ℓ ≤ N) :
    ev N (fun s => if Matches s ℓ i t then (1 : ℝ) else 0) = 1 / 2 ^ ℓ := by
  induction ℓ with
  | zero =>
    have : ∀ s : ℕ → ℤˣ, Matches s 0 i t := fun s k hk => absurd hk (Nat.not_lt_zero k)
    simp [this, ev_const]
  | succ ℓ ih =>
    rw [ev_congr (ind_matches_succ · ℓ i t), ev_add, ev_congr fun s => div_eq_inv_mul _ (2 : ℝ),
      ev_mul_left, ih (by omega), ev_congr fun s => div_eq_inv_mul _ (2 : ℝ), ev_mul_left,
      ev_fresh_sg (N := N) (by omega) _ (past_match hit)]
    rw [pow_succ]
    field_simp
    ring

end ConditionalDriftTestPower.Clocks
