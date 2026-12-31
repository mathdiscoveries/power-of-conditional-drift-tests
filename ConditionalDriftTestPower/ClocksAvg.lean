/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.RecordDefs

/-!
# Averages over fair sign strings

The average `ev N F` of a function of a sign sequence over all `2^N` strings of `N` signs, extended
by `1`. Fresh signs are orthogonal to the past, and a word of fresh signs is uniform.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks

open Finset

/-- A string of `N` signs, extended by `1`. -/
def extend {N : ℕ} (x : Fin N → ℤˣ) : ℕ → ℤˣ := fun p => if h : p < N then x ⟨p, h⟩ else 1

/-- The average of `F` over all strings of `N` signs. -/
noncomputable def ev (N : ℕ) (F : (ℕ → ℤˣ) → ℝ) : ℝ :=
  (∑ x : Fin N → ℤˣ, F (extend x)) / 2 ^ N

/-- `F` depends only on the positions below `b`. -/
def Past {α : Type*} (b : ℕ) (F : (ℕ → ℤˣ) → α) : Prop :=
  ∀ s s' : ℕ → ℤˣ, (∀ q < b, s q = s' q) → F s = F s'

/-- The word of length `ℓ` starting at position `a`. -/
def word (s : ℕ → ℤˣ) (a ℓ : ℕ) : Fin ℓ → ℤˣ := fun k => s (a + k)

theorem Past.mono {α : Type*} {b b' : ℕ} {F : (ℕ → ℤˣ) → α} (h : Past b F) (hb : b ≤ b') :
    Past b' F := fun s s' hs => h s s' fun q hq => hs q (lt_of_lt_of_le hq hb)

theorem units_sq (u : ℤˣ) : ((u : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

theorem units_abs (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

variable {N : ℕ}

theorem two_pow_pos' : (0 : ℝ) < 2 ^ N := by positivity

theorem ev_add (F G : (ℕ → ℤˣ) → ℝ) : ev N (fun s => F s + G s) = ev N F + ev N G := by
  simp only [ev, sum_add_distrib, add_div]

theorem ev_sub (F G : (ℕ → ℤˣ) → ℝ) : ev N (fun s => F s - G s) = ev N F - ev N G := by
  simp only [ev, sum_sub_distrib, sub_div]

theorem ev_mul_left (c : ℝ) (F : (ℕ → ℤˣ) → ℝ) : ev N (fun s => c * F s) = c * ev N F := by
  simp only [ev, ← mul_sum, mul_div_assoc]

theorem ev_neg (F : (ℕ → ℤˣ) → ℝ) : ev N (fun s => -F s) = -ev N F := by
  simp only [ev, sum_neg_distrib, neg_div]

theorem ev_sum {ι : Type*} (S : Finset ι) (F : ι → (ℕ → ℤˣ) → ℝ) :
    ev N (fun s => ∑ i ∈ S, F i s) = ∑ i ∈ S, ev N (F i) := by
  simp only [ev]
  rw [sum_comm, sum_div]

theorem ev_const (c : ℝ) : ev N (fun _ => c) = c := by
  simp only [ev, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_units_int,
    nsmul_eq_mul]
  push_cast
  field_simp

theorem ev_mono {F G : (ℕ → ℤˣ) → ℝ} (h : ∀ s, F s ≤ G s) : ev N F ≤ ev N G := by
  unfold ev
  gcongr with x
  exact h _

theorem ev_nonneg {F : (ℕ → ℤˣ) → ℝ} (h : ∀ s, 0 ≤ F s) : 0 ≤ ev N F := by
  have := ev_mono (N := N) h
  rwa [ev_const] at this

theorem ev_congr {F G : (ℕ → ℤˣ) → ℝ} (h : ∀ s, F s = G s) : ev N F = ev N G := by
  rw [show F = G from funext h]

theorem abs_ev_le (F : (ℕ → ℤˣ) → ℝ) : |ev N F| ≤ ev N (fun s => |F s|) := by
  rw [abs_le]
  constructor
  · rw [← neg_le_neg_iff, neg_neg, ← ev_neg]
    exact ev_mono fun s => neg_le_abs (F s)
  · exact ev_mono fun s => le_abs_self _

/-- Cauchy–Schwarz for the average. -/
theorem ev_mul_sq_le (F G : (ℕ → ℤˣ) → ℝ) :
    ev N (fun s => F s * G s) ^ 2 ≤ ev N (fun s => F s ^ 2) * ev N (fun s => G s ^ 2) := by
  simp only [ev, div_pow]
  rw [div_mul_div_comm, ← pow_two]
  gcongr
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem ev_sq_nonneg (F : (ℕ → ℤˣ) → ℝ) : 0 ≤ ev N (fun s => F s ^ 2) :=
  ev_nonneg fun _ => sq_nonneg _

theorem ev_mul_le (F G : (ℕ → ℤˣ) → ℝ) :
    ev N (fun s => F s * G s) ≤ √(ev N (fun s => F s ^ 2)) * √(ev N (fun s => G s ^ 2)) := by
  rw [← Real.sqrt_mul (ev_sq_nonneg F)]
  exact Real.le_sqrt_of_sq_le (ev_mul_sq_le F G)

theorem ev_abs_le_sqrt (F : (ℕ → ℤˣ) → ℝ) : ev N (fun s => |F s|) ≤ √(ev N (fun s => F s ^ 2)) := by
  have h := ev_mul_le (N := N) (fun s => |F s|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, ev_const, Real.sqrt_one] at h
  exact h

theorem ev_sq_le (F : (ℕ → ℤˣ) → ℝ) : ev N F ^ 2 ≤ ev N (fun s => F s ^ 2) := by
  have h := ev_mul_sq_le (N := N) F (fun _ => 1)
  simpa [ev_const] using h

/-- Minkowski's inequality for the average. -/
theorem sqrt_ev_add_sq_le (F G : (ℕ → ℤˣ) → ℝ) :
    √(ev N (fun s => (F s + G s) ^ 2)) ≤ √(ev N (fun s => F s ^ 2)) + √(ev N (fun s => G s ^ 2)) := by
  rw [Real.sqrt_le_left (by positivity)]
  have e : ev N (fun s => (F s + G s) ^ 2) =
      ev N (fun s => F s ^ 2) + 2 * ev N (fun s => F s * G s) + ev N (fun s => G s ^ 2) := by
    rw [← ev_mul_left, ← ev_add, ← ev_add]
    exact ev_congr fun s => by ring
  rw [e, add_sq, Real.sq_sqrt (ev_sq_nonneg F), Real.sq_sqrt (ev_sq_nonneg G)]
  have := ev_mul_le (N := N) F G
  nlinarith

theorem sqrt_ev_sum_sq_le {ι : Type*} (S : Finset ι) (F : ι → (ℕ → ℤˣ) → ℝ) :
    √(ev N (fun s => (∑ i ∈ S, F i s) ^ 2)) ≤ ∑ i ∈ S, √(ev N (fun s => F i s ^ 2)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ev_const]
  | insert a S ha ih =>
    simp only [sum_insert ha]
    exact (sqrt_ev_add_sq_le _ _).trans (by gcongr)

/-! ## Invariance under sign patterns -/

theorem extend_mul (x y : Fin N → ℤˣ) : extend (x * y) = extend x * extend y := by
  funext p
  simp only [extend, Pi.mul_apply]
  split_ifs <;> simp

/-- Multiplying by a fixed sign pattern supported below `N` preserves the average. -/
theorem ev_mul_pattern (g : ℕ → ℤˣ) (hg : ∀ q, N ≤ q → g q = 1) (F : (ℕ → ℤˣ) → ℝ) :
    ev N (fun s => F (g * s)) = ev N F := by
  have hge : extend (fun p : Fin N => g p) = g := by
    funext p
    simp only [extend]
    split_ifs with h
    · rfl
    · exact (hg p (not_lt.1 h)).symm
  have key : ∀ x : Fin N → ℤˣ, g * extend x = extend ((fun p : Fin N => g p) * x) := fun x => by
    rw [extend_mul, hge]
  unfold ev
  congr 1
  simp only [key]
  exact Fintype.sum_equiv (Equiv.mulLeft (fun p : Fin N => g p)) _ _ fun x => rfl

/-- The sign pattern `c` placed at the positions `a, …, a + ℓ - 1`. -/
def pattern (a ℓ : ℕ) (c : Fin ℓ → ℤˣ) : ℕ → ℤˣ :=
  fun q => if h : a ≤ q ∧ q < a + ℓ then c ⟨q - a, by omega⟩ else 1

theorem pattern_eq_one {a ℓ : ℕ} (c : Fin ℓ → ℤˣ) {q : ℕ} (hq : q < a ∨ a + ℓ ≤ q) :
    pattern a ℓ c q = 1 := by
  rw [pattern, dite_eq_right]
  omega

theorem word_pattern_mul (a ℓ : ℕ) (c : Fin ℓ → ℤˣ) (s : ℕ → ℤˣ) :
    word (pattern a ℓ c * s) a ℓ = c * word s a ℓ := by
  funext k
  simp only [word, Pi.mul_apply, pattern]
  rw [dite_eq_left (by omega)]
  congr 2
  ext
  simp

/-- A word of fresh signs is uniform and independent of the past. -/
theorem ev_word {ℓ a : ℕ} (ha : a + ℓ ≤ N) (G : (ℕ → ℤˣ) → (Fin ℓ → ℤˣ) → ℝ)
    (hG : ∀ w, Past a (fun s => G s w)) :
    ev N (fun s => G s (word s a ℓ)) = ev N (fun s => (∑ w, G s w) / 2 ^ ℓ) := by
  have h1 : ∀ c : Fin ℓ → ℤˣ, ev N (fun s => G s (word s a ℓ)) =
      ev N (fun s => G s (c * word s a ℓ)) := fun c => by
    rw [← ev_mul_pattern (pattern a ℓ c) (fun q hq => pattern_eq_one c (Or.inr (by omega)))]
    refine ev_congr fun s => ?_
    rw [word_pattern_mul]
    exact hG _ _ _ fun q hq => by rw [Pi.mul_apply, pattern_eq_one c (Or.inl hq), one_mul]
  have h2 : ∀ s : ℕ → ℤˣ, ∑ c : Fin ℓ → ℤˣ, G s (c * word s a ℓ) = ∑ w, G s w := fun s =>
    Fintype.sum_equiv (Equiv.mulRight (word s a ℓ)) _ _ fun c => rfl
  have hc : (Fintype.card (Fin ℓ → ℤˣ) : ℝ) = 2 ^ ℓ := by
    simp [Fintype.card_units_int]
  have h3 : (2 : ℝ) ^ ℓ * ev N (fun s => G s (word s a ℓ)) =
      ev N (fun s => ∑ w, G s w) := by
    rw [← hc, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    rw [sum_congr rfl fun c _ => h1 c, ← ev_sum]
    exact ev_congr h2
  simp only [div_eq_mul_inv]
  rw [ev_congr fun s => mul_comm _ _, ev_mul_left, ← h3]
  field_simp

/-- A fresh sign is orthogonal to every function of the earlier positions. -/
theorem ev_fresh {p : ℕ} (hp : p < N) (F : (ℕ → ℤˣ) → ℝ) (hF : Past p F) :
    ev N (fun s => F s * ((s p : ℤ) : ℝ)) = 0 := by
  have h := ev_word (N := N) (ℓ := 1) (a := p) (by omega) (fun s w => F s * ((w 0 : ℤ) : ℝ))
    fun w => fun s s' hs => by
      show F s * _ = F s' * _
      rw [hF s s' hs]
  simp only [word, Fin.val_zero, add_zero] at h
  rw [h]
  refine (ev_congr fun s => ?_).trans (ev_const 0)
  rw [show (∑ w : Fin 1 → ℤˣ, F s * ((w 0 : ℤ) : ℝ)) =
      ∑ u : ℤˣ, F s * ((u : ℤ) : ℝ) from
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) ℤˣ) _ _ fun w => rfl]
  rw [← mul_sum]
  have : ∑ u : ℤˣ, ((u : ℤ) : ℝ) = 0 := by
    rw [show (univ : Finset ℤˣ) = {1, -1} from rfl]
    simp
  rw [this]
  simp

/-! ## Sums of terms that are orthogonal at large separations -/

theorem card_near (ℓ T t : ℕ) :
    ((range T).filter fun t' => ¬ t + ℓ ≤ t' ∧ ¬ t' + ℓ ≤ t).card ≤ 2 * ℓ := by
  calc _ ≤ (Ico (t - ℓ) (t + ℓ)).card := by
        refine card_le_card fun t' ht' => ?_
        simp only [mem_filter, mem_range] at ht'
        simp only [mem_Ico]
        omega
    _ ≤ 2 * ℓ := by simp; omega

/-- If terms at separation at least `ℓ` are orthogonal, the mean square of their sum is at most
`2 ℓ` times the sum of their mean squares. -/
theorem ev_sq_sum_le (ℓ T : ℕ) (Y : ℕ → (ℕ → ℤˣ) → ℝ)
    (h : ∀ t t', t < T → t' < T → t + ℓ ≤ t' → ev N (fun s => Y t s * Y t' s) = 0) :
    ev N (fun s => (∑ t ∈ range T, Y t s) ^ 2) ≤
      2 * ℓ * ∑ t ∈ range T, ev N (fun s => Y t s ^ 2) := by
  classical
  set a : ℕ → ℝ := fun t => ev N (fun s => Y t s ^ 2) with ha
  have hpair : ∀ t t', t < T → t' < T → ev N (fun s => Y t s * Y t' s) ≤
      if ¬ t + ℓ ≤ t' ∧ ¬ t' + ℓ ≤ t then (a t + a t') / 2 else 0 := fun t t' ht ht' => by
    split_ifs with hn
    · have e : ev N (fun s => (Y t s ^ 2 + Y t' s ^ 2) / 2) = (a t + a t') / 2 := by
        rw [ev_congr fun s => div_eq_inv_mul _ _, ev_mul_left, ev_add]
        ring
      rw [← e]
      exact ev_mono fun s => by nlinarith [sq_nonneg (Y t s - Y t' s)]
    · rw [not_and_or, not_not, not_not] at hn
      rcases hn with hn | hn
      · exact (h t t' ht ht' hn).le
      · rw [ev_congr fun s => mul_comm (Y t s) (Y t' s)]
        exact (h t' t ht' ht hn).le
  have e : ev N (fun s => (∑ t ∈ range T, Y t s) ^ 2) =
      ∑ t ∈ range T, ∑ t' ∈ range T, ev N (fun s => Y t s * Y t' s) := by
    rw [← ev_congr (fun s => by rw [sq, sum_mul_sum]), ev_sum]
    exact sum_congr rfl fun t _ => ev_sum _ _
  rw [e]
  have hnn : ∀ t, 0 ≤ a t := fun t => ev_sq_nonneg _
  calc _ ≤ ∑ t ∈ range T, ∑ t' ∈ range T,
        (if ¬ t + ℓ ≤ t' ∧ ¬ t' + ℓ ≤ t then (a t + a t') / 2 else 0) :=
        sum_le_sum fun t ht => sum_le_sum fun t' ht' =>
          hpair t t' (mem_range.1 ht) (mem_range.1 ht')
    _ = ∑ t ∈ range T, ∑ t' ∈ range T,
        (if ¬ t + ℓ ≤ t' ∧ ¬ t' + ℓ ≤ t then a t else 0) := by
        have hs : ∑ t ∈ range T, ∑ t' ∈ range T,
            (if ¬ t + ℓ ≤ t' ∧ ¬ t' + ℓ ≤ t then a t' else 0) =
            ∑ t ∈ range T, ∑ t' ∈ range T,
            (if ¬ t + ℓ ≤ t' ∧ ¬ t' + ℓ ≤ t then a t else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
          congr 1
          exact propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
        have hsplit : ∀ t t', (if ¬ t + ℓ ≤ t' ∧ ¬ t' + ℓ ≤ t then (a t + a t') / 2 else 0) =
            (if ¬ t + ℓ ≤ t' ∧ ¬ t' + ℓ ≤ t then a t else 0) / 2 +
            (if ¬ t + ℓ ≤ t' ∧ ¬ t' + ℓ ≤ t then a t' else 0) / 2 := fun t t' => by
          split_ifs <;> ring
        simp only [hsplit, sum_add_distrib, ← sum_div, hs]
        ring
    _ = ∑ t ∈ range T, a t * ((range T).filter fun t' => ¬ t + ℓ ≤ t' ∧ ¬ t' + ℓ ≤ t).card := by
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ range T, a t * (2 * ℓ) := by
        gcongr with t
        · exact hnn t
        · exact_mod_cast card_near ℓ T t
    _ = _ := by rw [← sum_mul, mul_comm]

end ConditionalDriftTestPower.Clocks
