/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksWords
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Moments of the signed visit counts

The visit count `T_t` splits into the lagged part `V_t`, the visits at `i` whose next sign, at
`i + ℓ`, comes before `t`, and the near part `K_t` of at most `ℓ` visits. The queried word is fresh
for the lagged table, which gives the second and fourth moments.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks

open Finset

/-- The lagged visit sum `V_t`: visits at positions `i` with `i + ℓ < t`. -/
noncomputable def lagV (s : ℕ → ℤˣ) (ℓ t : ℕ) : ℝ :=
  ∑ i ∈ range (t - ℓ), if Matches s ℓ i t then sg s (i + ℓ) else 0

/-- The near visit sum `K_t`. -/
noncomputable def nearK (s : ℕ → ℤˣ) (ℓ t : ℕ) : ℝ :=
  ∑ i ∈ Ico (t - ℓ) t, if Matches s ℓ i t then sg s (i + ℓ) else 0

/-- The number of near visits. -/
noncomputable def nearC (s : ℕ → ℤˣ) (ℓ t : ℕ) : ℝ :=
  ∑ i ∈ Ico (t - ℓ) t, if Matches s ℓ i t then (1 : ℝ) else 0

/-- The number of lagged visits. -/
noncomputable def lagC (s : ℕ → ℤˣ) (ℓ t : ℕ) : ℝ :=
  ∑ i ∈ range (t - ℓ), if Matches s ℓ i t then (1 : ℝ) else 0

/-- The number of earlier visits to the current word. -/
noncomputable def cnt (s : ℕ → ℤˣ) (ℓ t : ℕ) : ℝ :=
  ∑ i ∈ range t, if Matches s ℓ i t then (1 : ℝ) else 0

/-- The sum of squares of the table. -/
noncomputable def sqSum (s : ℕ → ℤˣ) (ℓ L : ℕ) : ℝ := ∑ w, tab s ℓ L w ^ 2

variable {s : ℕ → ℤˣ} {ℓ t : ℕ}

namespace MomentsAux

/-! ### Auxiliary facts -/

theorem ite_matches {α : Type*} (s : ℕ → ℤˣ) (ℓ i t : ℕ) (a b : α) :
    (if Matches s ℓ i t then a else b) = if word s i ℓ = word s t ℓ then a else b := by
  by_cases h : Matches s ℓ i t
  · rw [ite_eq_left h, ite_eq_left ((matches_iff s ℓ i t).1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((matches_iff s ℓ i t).2 h')]

theorem tT_eq_sum (s : ℕ → ℤˣ) (ℓ t : ℕ) :
    tT s ℓ t = ∑ i ∈ range t, if Matches s ℓ i t then sg s (i + ℓ) else 0 := by
  unfold tT tab
  exact sum_congr rfl fun i _ => (ite_matches s ℓ i t _ _).symm

theorem abs_ite_sg (p : Prop) [Decidable p] (s : ℕ → ℤˣ) (i : ℕ) :
    |if p then sg s i else 0| = if p then (1 : ℝ) else 0 := by
  split_ifs
  · exact abs_sg s i
  · exact abs_zero

theorem sum_ind_nat (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ i ∈ S, if p i then (1 : ℝ) else 0) = ((S.filter p).card : ℕ) := by
  rw [sum_boole]

theorem sum_sg_int (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (s : ℕ → ℤˣ) (ℓ : ℕ) :
    ∃ z : ℤ, (∑ i ∈ S, if p i then sg s (i + ℓ) else 0) = z := by
  refine ⟨∑ i ∈ S, if p i then ((s (i + ℓ) : ℤˣ) : ℤ) else 0, ?_⟩
  push_cast
  rfl

/-- For terms with `x² = |x|`, the off-diagonal part of a squared sum is dominated by that of the
absolute values. -/
theorem abs_sq_sum_sub_le {ι : Type*} (S : Finset ι) (x : ι → ℝ) (hx : ∀ i, x i ^ 2 = |x i|) :
    |(∑ i ∈ S, x i) ^ 2 - (∑ i ∈ S, |x i|)| ≤ (∑ i ∈ S, |x i|) ^ 2 - ∑ i ∈ S, |x i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hV : |∑ i ∈ S, x i| ≤ ∑ i ∈ S, |x i| := abs_sum_le_sum_abs _ _
    set V := ∑ i ∈ S, x i
    set C := ∑ i ∈ S, |x i|
    have h1 : |x a * V| ≤ |x a| * C := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
    have h2 := hx a
    have h3 : |x a| ^ 2 = |x a| := by rw [sq_abs, h2]
    have e1 : (x a + V) ^ 2 - (|x a| + C) = (V ^ 2 - C) + 2 * (x a * V) := by
      rw [add_sq, h2]; ring
    have e2 : (|x a| + C) ^ 2 - (|x a| + C) = (C ^ 2 - C) + 2 * (|x a| * C) := by
      rw [add_sq, h3]; ring
    rw [e1, e2]
    rw [abs_le] at ih h1 ⊢
    constructor <;> linarith [ih.1, ih.2, h1.1, h1.2]

end MomentsAux

open MomentsAux

/-! ### Decompositions and pointwise bounds -/

theorem lagV_eq_tab (s : ℕ → ℤˣ) (ℓ t : ℕ) : lagV s ℓ t = tab s ℓ (t - ℓ) (word s t ℓ) := by
  exact sum_congr rfl fun i _ => ite_matches s ℓ i t _ _

theorem tT_eq_add (s : ℕ → ℤˣ) (ℓ t : ℕ) : tT s ℓ t = lagV s ℓ t + nearK s ℓ t := by
  rw [tT_eq_sum]
  exact (sum_range_add_sum_Ico _ (Nat.sub_le t ℓ)).symm

theorem cnt_eq_add (s : ℕ → ℤˣ) (ℓ t : ℕ) : cnt s ℓ t = lagC s ℓ t + nearC s ℓ t := by
  exact (sum_range_add_sum_Ico _ (Nat.sub_le t ℓ)).symm

theorem abs_nearK_le (s : ℕ → ℤˣ) (ℓ t : ℕ) : |nearK s ℓ t| ≤ nearC s ℓ t := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun i _ => abs_ite_sg _ s _

theorem nearC_nonneg (s : ℕ → ℤˣ) (ℓ t : ℕ) : 0 ≤ nearC s ℓ t := by
  exact sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem nearC_le (s : ℕ → ℤˣ) (ℓ t : ℕ) : nearC s ℓ t ≤ ℓ := by
  have h : nearC s ℓ t ≤ ∑ i ∈ Ico (t - ℓ) t, (1 : ℝ) :=
    sum_le_sum fun i _ => by split_ifs <;> norm_num
  refine h.trans ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  exact_mod_cast (by omega : t - (t - ℓ) ≤ ℓ)

/-- A nonzero near count is at least one. -/
theorem one_le_nearC (s : ℕ → ℤˣ) (ℓ t : ℕ) (h : nearC s ℓ t ≠ 0) : 1 ≤ nearC s ℓ t := by
  rw [nearC, sum_ind_nat] at h ⊢
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h)

theorem nearK_eq_zero (s : ℕ → ℤˣ) (ℓ t : ℕ) (h : nearC s ℓ t = 0) : nearK s ℓ t = 0 := by
  have h1 := abs_nearK_le s ℓ t
  rw [h] at h1
  exact abs_nonpos_iff.1 h1

theorem abs_lagV_le (s : ℕ → ℤˣ) (ℓ t : ℕ) : |lagV s ℓ t| ≤ lagC s ℓ t := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun i _ => abs_ite_sg _ s _

theorem lagC_nonneg (s : ℕ → ℤˣ) (ℓ t : ℕ) : 0 ≤ lagC s ℓ t := by
  exact sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem lagC_le_sq (s : ℕ → ℤˣ) (ℓ t : ℕ) : lagC s ℓ t ≤ lagC s ℓ t ^ 2 := by
  rw [lagC, sum_ind_nat]
  exact_mod_cast Nat.le_self_pow two_ne_zero _

theorem abs_lagV_sq_sub_le (s : ℕ → ℤˣ) (ℓ t : ℕ) :
    |lagV s ℓ t ^ 2 - lagC s ℓ t| ≤ lagC s ℓ t ^ 2 - lagC s ℓ t := by
  have h := abs_sq_sum_sub_le (range (t - ℓ))
    (fun i => if Matches s ℓ i t then sg s (i + ℓ) else 0) fun i => by
      rw [abs_ite_sg]
      split_ifs
      · exact sg_sq s _
      · norm_num
  simp only [abs_ite_sg] at h
  exact h

theorem lagV_int (s : ℕ → ℤˣ) (ℓ t : ℕ) : ∃ z : ℤ, lagV s ℓ t = z := by
  exact sum_sg_int _ _ s ℓ

theorem tT_int (s : ℕ → ℤˣ) (ℓ t : ℕ) : ∃ z : ℤ, tT s ℓ t = z := by
  exact ⟨_, (wordSum_eq s ℓ t).symm⟩

theorem tab_int (s : ℕ → ℤˣ) (ℓ L : ℕ) (w : Fin ℓ → ℤˣ) : ∃ z : ℤ, tab s ℓ L w = z := by
  exact sum_sg_int _ _ s ℓ

theorem lagC_nat (s : ℕ → ℤˣ) (ℓ t : ℕ) : ∃ k : ℕ, lagC s ℓ t = k := by
  exact ⟨_, sum_ind_nat _ _⟩

namespace MomentsAux

theorem past_matches_iff {ℓ i t b : ℕ} (hi : i ≤ t) (hb : t + ℓ ≤ b) {s s' : ℕ → ℤˣ}
    (h : ∀ q < b, s q = s' q) : Matches s ℓ i t ↔ Matches s' ℓ i t := by
  rw [matches_iff, matches_iff, word_congr h (by omega : i + ℓ ≤ b), word_congr h hb]

theorem past_ind {ℓ i t : ℕ} (hi : i ≤ t) :
    Past (t + ℓ) (fun s => if Matches s ℓ i t then (1 : ℝ) else 0) := fun s s' h => by
  beta_reduce
  have e := past_matches_iff hi le_rfl h
  by_cases hm : Matches s ℓ i t
  · rw [ite_eq_left hm, ite_eq_left (e.1 hm)]
  · rw [ite_eq_right hm, ite_eq_right fun h' => hm (e.2 h')]

theorem past_sum {ι : Type*} {b : ℕ} (S : Finset ι) (F : ι → (ℕ → ℤˣ) → ℝ)
    (h : ∀ i ∈ S, Past b (F i)) : Past b (fun s => ∑ i ∈ S, F i s) :=
  fun s s' hs => sum_congr rfl fun i hi => h i hi s s' hs

theorem add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have h : 8 * a ^ 4 + 8 * b ^ 4 - (a + b) ^ 4 =
      4 * (a ^ 2 - b ^ 2) ^ 2 + (a - b) ^ 2 * (2 * (a ^ 2 + b ^ 2) + (a + b) ^ 2) := by ring
  have h2 : 0 ≤ 4 * (a ^ 2 - b ^ 2) ^ 2 +
      (a - b) ^ 2 * (2 * (a ^ 2 + b ^ 2) + (a + b) ^ 2) := by positivity
  linarith

theorem nearK_sq_le (s : ℕ → ℤˣ) (ℓ t : ℕ) : nearK s ℓ t ^ 2 ≤ ℓ * nearC s ℓ t := by
  have h1 := abs_nearK_le s ℓ t
  have h2 := nearC_le s ℓ t
  have h3 := nearC_nonneg s ℓ t
  rw [← sq_abs]
  nlinarith [abs_nonneg (nearK s ℓ t)]

theorem nearK_four_le (s : ℕ → ℤˣ) (ℓ t : ℕ) : nearK s ℓ t ^ 4 ≤ ℓ ^ 3 * nearC s ℓ t := by
  have h1 := nearK_sq_le s ℓ t
  have h2 := nearC_le s ℓ t
  have h3 := nearC_nonneg s ℓ t
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  calc nearK s ℓ t ^ 4 = (nearK s ℓ t ^ 2) ^ 2 := by ring
    _ ≤ (ℓ * nearC s ℓ t) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = ℓ ^ 2 * nearC s ℓ t * nearC s ℓ t := by ring
    _ ≤ ℓ ^ 2 * nearC s ℓ t * ℓ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-! ### The unsigned table -/

/-- The number of visits to `w` among the first `L` words. -/
noncomputable def ctab (s : ℕ → ℤˣ) (ℓ L : ℕ) (w : Fin ℓ → ℤˣ) : ℝ :=
  ∑ i ∈ range L, if word s i ℓ = w then (1 : ℝ) else 0

theorem cnt_eq_ctab (s : ℕ → ℤˣ) (ℓ L : ℕ) : cnt s ℓ L = ctab s ℓ L (word s L ℓ) :=
  sum_congr rfl fun i _ => ite_matches s ℓ i L _ _

theorem lagC_eq_ctab (s : ℕ → ℤˣ) (ℓ t : ℕ) : lagC s ℓ t = ctab s ℓ (t - ℓ) (word s t ℓ) :=
  sum_congr rfl fun i _ => ite_matches s ℓ i t _ _

theorem sum_ctab (s : ℕ → ℤˣ) (ℓ L : ℕ) : ∑ w, ctab s ℓ L w = L := by
  classical
  simp only [ctab]
  rw [sum_comm]
  simp

theorem sum_ctab_sq_succ (s : ℕ → ℤˣ) (ℓ L : ℕ) :
    ∑ w, ctab s ℓ (L + 1) w ^ 2 = ∑ w, ctab s ℓ L w ^ 2 + (2 * cnt s ℓ L + 1) := by
  classical
  have h : ∀ w, ctab s ℓ (L + 1) w ^ 2 = ctab s ℓ L w ^ 2 +
      if word s L ℓ = w then 2 * cnt s ℓ L + 1 else 0 := fun w => by
    rw [show ctab s ℓ (L + 1) w = ctab s ℓ L w + if word s L ℓ = w then (1 : ℝ) else 0 from
      sum_range_succ _ _]
    by_cases hw : word s L ℓ = w
    · subst hw
      rw [cnt_eq_ctab, ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hw, ite_eq_right hw, add_zero, add_zero]
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

theorem past_ctab_lag (ℓ t : ℕ) (w : Fin ℓ → ℤˣ) : Past t (fun s => ctab s ℓ (t - ℓ) w) :=
  fun s s' h => by
    simp only [ctab]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [word_congr h (by omega : i + ℓ ≤ t)]

end MomentsAux

/-! ### Dependence on the past -/

theorem past_lagV (ℓ t : ℕ) : Past (t + ℓ) (fun s => lagV s ℓ t) := by
  exact past_sum _ _ fun i hi => by
    have := mem_range.1 hi
    exact past_match (by omega)

theorem past_nearC (ℓ t : ℕ) : Past (t + ℓ) (fun s => nearC s ℓ t) := by
  exact past_sum _ _ fun i hi => past_ind (mem_Ico.1 hi).2.le

theorem past_cnt (ℓ t : ℕ) : Past (t + ℓ) (fun s => cnt s ℓ t) := by
  exact past_sum _ _ fun i hi => past_ind (mem_range.1 hi).le

theorem past_sqSum {ℓ L b : ℕ} (h : L + ℓ ≤ b) : Past b (fun s => sqSum s ℓ L) := by
  refine past_sum _ _ fun w _ s s' hs => ?_
  rw [show tab s ℓ L w = tab s' ℓ L w from past_tab h w s s' hs]

variable {N : ℕ}

theorem ev_cnt (h : t + ℓ ≤ N) : ev N (fun s => cnt s ℓ t) = t / 2 ^ ℓ := by
  unfold cnt
  rw [ev_sum, sum_congr rfl fun i hi => ev_match (mem_range.1 hi) h, sum_const, card_range,
    nsmul_eq_mul, mul_one_div]

theorem ev_nearC_le (h : t + ℓ ≤ N) : ev N (fun s => nearC s ℓ t) ≤ ℓ / 2 ^ ℓ := by
  unfold nearC
  rw [ev_sum, sum_congr rfl fun i hi => ev_match (mem_Ico.1 hi).2 h, sum_const, Nat.card_Ico,
    nsmul_eq_mul, mul_one_div]
  gcongr
  omega

theorem ev_lagV_sq (h : t + ℓ ≤ N) :
    ev N (fun s => lagV s ℓ t ^ 2) = ((t - ℓ : ℕ) : ℝ) / 2 ^ ℓ := by
  rw [ev_congr fun s => by rw [lagV_eq_tab],
    ev_word h (fun s w => tab s ℓ (t - ℓ) w ^ 2) fun w s s' hs => by
      beta_reduce
      rw [show tab s ℓ (t - ℓ) w = tab s' ℓ (t - ℓ) w from past_tab_lag ℓ t w s s' hs],
    ev_congr fun s => div_eq_inv_mul _ _, ev_mul_left]
  by_cases ht : ℓ ≤ t
  · rw [ev_sum_tab_sq ℓ (by omega), div_eq_inv_mul]
  · rw [show t - ℓ = 0 by omega]
    simp [tab_zero, ev_const]

theorem ev_lagV_four (h : t + ℓ ≤ N) :
    ev N (fun s => lagV s ℓ t ^ 4) =
      (((t - ℓ : ℕ) : ℝ) + 6 * ∑ i ∈ range (t - ℓ), ev N (fun s => tT s ℓ i ^ 2)) / 2 ^ ℓ := by
  rw [ev_congr fun s => by rw [lagV_eq_tab],
    ev_word h (fun s w => tab s ℓ (t - ℓ) w ^ 4) fun w s s' hs => by
      beta_reduce
      rw [show tab s ℓ (t - ℓ) w = tab s' ℓ (t - ℓ) w from past_tab_lag ℓ t w s s' hs],
    ev_congr fun s => div_eq_inv_mul _ _, ev_mul_left]
  by_cases ht : ℓ ≤ t
  · rw [ev_sum_tab_four ℓ (by omega), div_eq_inv_mul]
  · rw [show t - ℓ = 0 by omega]
    simp [tab_zero, ev_const]

/-- `E T_t² ≤ 2 (t + ℓ²) / 2^ℓ`. -/
theorem ev_tT_sq_le (h : t + ℓ ≤ N) :
    ev N (fun s => tT s ℓ t ^ 2) ≤ 2 * (t + ℓ ^ 2) / 2 ^ ℓ := by
  have h1 : ev N (fun s => tT s ℓ t ^ 2) ≤
      ev N (fun s => 2 * lagV s ℓ t ^ 2 + 2 * ℓ * nearC s ℓ t) := ev_mono fun s => by
    rw [tT_eq_add]
    nlinarith [nearK_sq_le s ℓ t, sq_nonneg (lagV s ℓ t - nearK s ℓ t)]
  rw [ev_add, ev_mul_left, ev_mul_left, ev_lagV_sq h] at h1
  have h2 := ev_nearC_le h
  have h3 : ((t - ℓ : ℕ) : ℝ) / 2 ^ ℓ ≤ t / 2 ^ ℓ := by
    gcongr
    omega
  have h4 : 2 * (ℓ : ℝ) * ev N (fun s => nearC s ℓ t) ≤ 2 * ℓ * (ℓ / 2 ^ ℓ) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  calc _ ≤ 2 * ((t : ℝ) / 2 ^ ℓ) + 2 * ℓ * (ℓ / 2 ^ ℓ) := by linarith
    _ = _ := by ring

theorem ev_lagV_four_le (h : t + ℓ ≤ N) :
    ev N (fun s => lagV s ℓ t ^ 4) ≤ (t + 12 * t * (t + ℓ ^ 2) / 2 ^ ℓ) / 2 ^ ℓ := by
  rw [ev_lagV_four h]
  have hsum : ∑ i ∈ range (t - ℓ), ev N (fun s => tT s ℓ i ^ 2) ≤
      t * (2 * (t + ℓ ^ 2) / 2 ^ ℓ) := by
    calc _ ≤ ∑ _i ∈ range (t - ℓ), 2 * ((t : ℝ) + ℓ ^ 2) / 2 ^ ℓ := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_range] at hi
          refine (ev_tT_sq_le (by omega)).trans ?_
          gcongr
          omega
      _ = ((t - ℓ : ℕ) : ℝ) * (2 * (t + ℓ ^ 2) / 2 ^ ℓ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := by
          gcongr
          omega
  have h3 : ((t - ℓ : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t ℓ
  have e : 12 * (t : ℝ) * (t + ℓ ^ 2) / 2 ^ ℓ = 6 * (t * (2 * (t + ℓ ^ 2) / 2 ^ ℓ)) := by ring
  rw [e]
  gcongr

theorem ev_tT_four_le (h : t + ℓ ≤ N) :
    ev N (fun s => tT s ℓ t ^ 4) ≤
      8 * ((t + 12 * t * (t + ℓ ^ 2) / 2 ^ ℓ) / 2 ^ ℓ) + 8 * ℓ ^ 4 / 2 ^ ℓ := by
  have h1 : ev N (fun s => tT s ℓ t ^ 4) ≤
      ev N (fun s => 8 * lagV s ℓ t ^ 4 + 8 * ℓ ^ 3 * nearC s ℓ t) := ev_mono fun s => by
    rw [tT_eq_add]
    have h2 := nearK_four_le s ℓ t
    have h3 := add_pow_four_le (lagV s ℓ t) (nearK s ℓ t)
    linarith
  rw [ev_add, ev_mul_left, ev_mul_left] at h1
  have h2 := ev_lagV_four_le h
  have h4 : 8 * (ℓ : ℝ) ^ 3 * ev N (fun s => nearC s ℓ t) ≤ 8 * ℓ ^ 3 * (ℓ / 2 ^ ℓ) :=
    mul_le_mul_of_nonneg_left (ev_nearC_le h) (by positivity)
  have e : 8 * (ℓ : ℝ) ^ 4 / 2 ^ ℓ = 8 * ℓ ^ 3 * (ℓ / 2 ^ ℓ) := by ring
  rw [e]
  linarith

namespace MomentsAux

theorem ev_sum_ctab_sq (ℓ : ℕ) {L : ℕ} (hL : L + ℓ ≤ N) :
    ev N (fun s => ∑ w, ctab s ℓ L w ^ 2) = L + L * (L - 1) / 2 ^ ℓ := by
  induction L with
  | zero => simp [ctab, ev_const]
  | succ L ih =>
    rw [ev_congr fun s => sum_ctab_sq_succ s ℓ L, ev_add, ih (by omega), ev_add, ev_mul_left,
      ev_cnt (by omega), ev_const]
    push_cast
    ring

end MomentsAux

/-- The mean number of ordered pairs of distinct lagged visits. -/
theorem ev_lagC_sq_sub_le (h : t + ℓ ≤ N) :
    ev N (fun s => lagC s ℓ t ^ 2 - lagC s ℓ t) ≤ (t : ℝ) ^ 2 / (2 ^ ℓ) ^ 2 := by
  rw [ev_congr fun s => by rw [lagC_eq_ctab],
    ev_word h (fun s w => ctab s ℓ (t - ℓ) w ^ 2 - ctab s ℓ (t - ℓ) w) fun w s s' hs => by
      beta_reduce
      rw [show ctab s ℓ (t - ℓ) w = ctab s' ℓ (t - ℓ) w from past_ctab_lag ℓ t w s s' hs],
    ev_congr fun s => div_eq_inv_mul _ _, ev_mul_left]
  simp only [sum_sub_distrib, sum_ctab]
  rw [ev_sub, ev_const]
  by_cases ht : ℓ ≤ t
  · rw [ev_sum_ctab_sq ℓ (by omega), add_sub_cancel_left]
    have h3 : ((t - ℓ : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t ℓ
    have h4 : (0 : ℝ) ≤ ((t - ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : ((2 : ℝ) ^ ℓ)⁻¹ * (((t - ℓ : ℕ) : ℝ) * (((t - ℓ : ℕ) : ℝ) - 1) / 2 ^ ℓ) =
        ((t - ℓ : ℕ) : ℝ) * (((t - ℓ : ℕ) : ℝ) - 1) / (2 ^ ℓ) ^ 2 := by
      field_simp
    rw [e]
    gcongr
    nlinarith
  · rw [show t - ℓ = 0 by omega]
    simp only [ctab, range_zero, sum_empty]
    simp [ev_const]
    positivity

namespace MomentsAux

theorem card_words (ℓ : ℕ) : Fintype.card (Fin ℓ → ℤˣ) = 2 ^ ℓ := by
  simp [Fintype.card_units_int]

theorem past_sqSum_lag (ℓ t : ℕ) : Past t (fun s => sqSum s ℓ (t - ℓ)) :=
  past_sum _ _ fun w _ s s' hs => by
    rw [show tab s ℓ (t - ℓ) w = tab s' ℓ (t - ℓ) w from past_tab_lag ℓ t w s s' hs]

end MomentsAux

/-- Given the positions before `t`, the mean of `V_t²` is `2^{-ℓ} ∑_w M_{t-ℓ}(w)²`. -/
theorem ev_lagV_sq_cond (h : t + ℓ ≤ N) (F : (ℕ → ℤˣ) → ℝ) (hF : Past t F) :
    ev N (fun s => F s * (lagV s ℓ t ^ 2 - sqSum s ℓ (t - ℓ) / 2 ^ ℓ)) = 0 := by
  rw [ev_congr fun s => by rw [lagV_eq_tab],
    ev_word h (fun s w => F s * (tab s ℓ (t - ℓ) w ^ 2 - sqSum s ℓ (t - ℓ) / 2 ^ ℓ))
      fun w s s' hs => by
        beta_reduce
        rw [hF s s' hs, show tab s ℓ (t - ℓ) w = tab s' ℓ (t - ℓ) w from
          past_tab_lag ℓ t w s s' hs, show sqSum s ℓ (t - ℓ) = sqSum s' ℓ (t - ℓ) from
          past_sqSum_lag ℓ t s s' hs]]
  refine (ev_congr fun s => ?_).trans (ev_const 0)
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, card_words, nsmul_eq_mul]
  push_cast
  rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ ℓ ≠ 0), ← sqSum, sub_self, mul_zero, zero_div]

theorem ev_sqSum_div_sq_le (h : t + ℓ ≤ N) :
    ev N (fun s => (sqSum s ℓ (t - ℓ) / 2 ^ ℓ) ^ 2) ≤ ev N (fun s => lagV s ℓ t ^ 4) := by
  rw [ev_congr (F := fun s => lagV s ℓ t ^ 4) fun s => by rw [lagV_eq_tab],
    ev_word h (fun s w => tab s ℓ (t - ℓ) w ^ 4) fun w s s' hs => by
      beta_reduce
      rw [show tab s ℓ (t - ℓ) w = tab s' ℓ (t - ℓ) w from past_tab_lag ℓ t w s s' hs]]
  refine ev_mono fun s => ?_
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin ℓ → ℤˣ)))
    (f := fun w => tab s ℓ (t - ℓ) w ^ 2)
  rw [card_univ, card_words] at h1
  push_cast at h1
  have e : ∀ w, (tab s ℓ (t - ℓ) w ^ 2) ^ 2 = tab s ℓ (t - ℓ) w ^ 4 := fun w => by ring
  simp only [e] at h1
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  unfold sqSum
  calc _ ≤ (2 ^ ℓ * ∑ w, tab s ℓ (t - ℓ) w ^ 4) * 2 ^ ℓ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

namespace MomentsAux

theorem sqSum_sub_eq (s : ℕ → ℤˣ) (ℓ L : ℕ) :
    sqSum s ℓ L - L = ∑ i ∈ range L, 2 * tT s ℓ i * sg s (i + ℓ) := by
  induction L with
  | zero => simp [sqSum, tab_zero]
  | succ L ih =>
    rw [sum_range_succ, ← ih, sqSum, sum_tab_succ (fun x => x ^ 2) s ℓ L, ← sqSum]
    have := sg_sq s (L + ℓ)
    push_cast
    nlinarith

end MomentsAux

/-- `∑_w M_L(w)² - L` is a sum of orthogonal increments `2 T_i S_{i+ℓ}`. -/
theorem ev_sqSum_sub_sq_le {L : ℕ} (h : L + ℓ ≤ N) :
    ev N (fun s => (sqSum s ℓ L - L) ^ 2) ≤ 8 * ∑ i ∈ range L, ev N (fun s => tT s ℓ i ^ 2) := by
  rw [ev_congr fun s => by rw [sqSum_sub_eq]]
  refine (ev_sq_sum_le 1 L (fun i s => 2 * tT s ℓ i * sg s (i + ℓ))
    fun i j _ hj hij => ?_).trans (le_of_eq ?_)
  · rw [ev_congr fun s => (mul_assoc _ _ _).symm]
    refine ev_fresh_sg (by omega)
      (fun s => 2 * tT s ℓ i * sg s (i + ℓ) * (2 * tT s ℓ j)) fun s s' hs => ?_
    beta_reduce
    rw [show tT s ℓ i = tT s' ℓ i from past_tT (by omega) s s' hs,
      show tT s ℓ j = tT s' ℓ j from past_tT le_rfl s s' hs, sg, sg, hs (i + ℓ) (by omega)]
  · have e : ∀ i, ev N (fun s => (2 * tT s ℓ i * sg s (i + ℓ)) ^ 2) =
        4 * ev N (fun s => tT s ℓ i ^ 2) := fun i => by
      rw [← ev_mul_left]
      refine ev_congr fun s => ?_
      rw [mul_pow, sg_sq]
      ring
    simp only [e]
    rw [← mul_sum]
    push_cast
    ring

end ConditionalDriftTestPower.Clocks
