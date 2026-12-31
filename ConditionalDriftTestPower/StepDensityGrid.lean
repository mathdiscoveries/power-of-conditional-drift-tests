/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.PathDefs
public import Mathlib.Data.Finset.Sort

/-!
# Refining a grid

Every finite set of times lies on a grid of small mesh, and sums over a grid can be written over any
finer grid.
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace StepDensity

theorem sum_fin_sub (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih fun i => f i.castSucc
    simp only [← Fin.castSucc_succ] at this ⊢
    rw [this]
    simp

theorem time_mem (p : Grid) (i : Fin (p.size + 1)) : p.time i ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [← p.time_zero]; exact p.time_strictMono.monotone (Fin.zero_le i)
  · rw [← p.time_last]; exact p.time_strictMono.monotone (Fin.le_last i)

/-- Every time of `p` is a time of `q`. -/
def Refines (q p : Grid) : Prop := ∀ i, ∃ l, q.time l = p.time i

theorem Refines.refl (p : Grid) : Refines p p := fun i => ⟨i, rfl⟩

/-- Every finite set of times in `[0, 1]` lies on a grid. -/
theorem exists_grid (F : Finset ℝ) (hF : ∀ x ∈ F, x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : Grid, ∀ x ∈ F, ∃ i, p.time i = x := by
  classical
  set A : Finset ℝ := insert 0 (insert 1 F) with hA
  have hAI : ∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [hA, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · simp
    · simp
    · exact hF x hx
  have h0 : (0 : ℝ) ∈ A := by simp [hA]
  have h1 : (1 : ℝ) ∈ A := by simp [hA]
  have hc : A.card = (A.card - 1) + 1 := (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨0, h0⟩)).symm
  let e := A.orderEmbOfFin hc
  have hr : ∀ x ∈ A, ∃ i, e i = x := by
    intro x hx
    have : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact this
  have hm : ∀ i, e i ∈ A := fun i => Finset.orderEmbOfFin_mem A hc i
  refine ⟨⟨A.card - 1, e, ?_, ?_, e.strictMono⟩, fun x hx => hr x (by simp [hA, hx])⟩
  · obtain ⟨i, hi⟩ := hr 0 h0
    exact le_antisymm (hi ▸ e.monotone (Fin.zero_le i)) (hAI _ (hm _)).1
  · obtain ⟨i, hi⟩ := hr 1 h1
    exact le_antisymm (hAI _ (hm _)).2 (hi ▸ e.monotone (Fin.le_last i))

/-- Every finite set of times in `[0, 1]` lies on a grid with short intervals. -/
theorem exists_grid_mesh (F : Finset ℝ) (hF : ∀ x ∈ F, x ∈ Set.Icc (0 : ℝ) 1) {η : ℝ}
    (hη : 0 < η) :
    ∃ p : Grid, (∀ x ∈ F, ∃ i, p.time i = x) ∧
      ∀ i : Fin p.size, p.time i.succ - p.time i.castSucc ≤ η := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 1 / η).trans hN
  have hN1 : 1 / (N : ℝ) ≤ η := by
    rw [div_le_iff₀ hN0]
    rw [div_lt_iff₀ hη] at hN
    linarith
  obtain ⟨p, hp⟩ := exists_grid (F ∪ (Finset.range (N + 1)).image fun k : ℕ => (k : ℝ) / N) (by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hF x hx
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      have : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      exact ⟨by positivity, (div_le_one hN0).2 this⟩)
  refine ⟨p, fun x hx => hp x (Finset.mem_union_left _ hx), fun i => ?_⟩
  set k : ℕ := ⌊p.time i.castSucc * N⌋₊ with hk
  have ht0 := (time_mem p i.castSucc).1
  have hlt : p.time i.castSucc < ((k + 1 : ℕ) : ℝ) / N := by
    rw [lt_div_iff₀ hN0]
    push_cast
    exact Nat.lt_floor_add_one _
  have hle : (k : ℝ) / N ≤ p.time i.castSucc := by
    rw [div_le_iff₀ hN0]
    exact Nat.floor_le (by positivity)
  have hkN : k + 1 ≤ N := by
    have h1 : p.time i.castSucc < 1 := by
      rw [← p.time_last]
      exact p.time_strictMono (Fin.castSucc_lt_last i)
    have : (k : ℝ) < N := by
      rw [div_le_iff₀ hN0] at hle
      nlinarith
    exact_mod_cast this
  obtain ⟨l, hl⟩ := hp (((k + 1 : ℕ) : ℝ) / N) (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 (by omega), rfl⟩))
  have h2 : i.castSucc < l := p.time_strictMono.lt_iff_lt.1 (hl ▸ hlt)
  have h3 : p.time i.succ ≤ ((k + 1 : ℕ) : ℝ) / N :=
    hl ▸ p.time_strictMono.monotone (Fin.castSucc_lt_iff_succ_le.1 h2)
  have h4 : ((k + 1 : ℕ) : ℝ) / N = (k : ℝ) / N + 1 / N := by push_cast; ring
  linarith

/-- The interval of `p` that contains a given interval of a finer grid. -/
theorem exists_index {q p : Grid} (h : Refines q p) (l : Fin q.size) :
    ∃ i : Fin p.size, p.time i.castSucc ≤ q.time l.castSucc ∧ q.time l.succ ≤ p.time i.succ := by
  classical
  have h0 : p.time 0 ≤ q.time l.castSucc := by rw [p.time_zero]; exact (time_mem q _).1
  have h1 : q.time l.castSucc < p.time (Fin.last _) := by
    rw [p.time_last, ← q.time_last]
    exact q.time_strictMono (Fin.castSucc_lt_last l)
  have key : ∃ i : Fin p.size, p.time i.castSucc ≤ q.time l.castSucc ∧
      q.time l.castSucc < p.time i.succ := by
    by_contra hcon
    push Not at hcon
    have : ∀ i : Fin (p.size + 1), p.time i ≤ q.time l.castSucc := by
      intro i
      induction i using Fin.induction with
      | zero => exact h0
      | succ i ih => exact hcon i ih
    exact absurd (this (Fin.last _)) (not_le.2 h1)
  obtain ⟨i, hi, hi'⟩ := key
  refine ⟨i, hi, ?_⟩
  obtain ⟨m, hm⟩ := h i.succ
  rw [← hm] at hi' ⊢
  exact q.time_strictMono.monotone (Fin.castSucc_lt_iff_succ_le.1 (q.time_strictMono.lt_iff_lt.1 hi'))

/-- The index of the interval of `p` that contains a given interval of a finer grid. -/
noncomputable def index {q p : Grid} (h : Refines q p) (l : Fin q.size) : Fin p.size :=
  (exists_index h l).choose

theorem index_left {q p : Grid} (h : Refines q p) (l : Fin q.size) :
    p.time (index h l).castSucc ≤ q.time l.castSucc := (exists_index h l).choose_spec.1

theorem index_right {q p : Grid} (h : Refines q p) (l : Fin q.size) :
    q.time l.succ ≤ p.time (index h l).succ := (exists_index h l).choose_spec.2

/-- A sum of increments with coefficients on a grid can be written over any finer grid. -/
theorem sum_refine {q p : Grid} (h : Refines q p) (f : Fin p.size → ℝ) (M : ℝ → ℝ) :
    ∑ l, f (index h l) * (M (q.time l.succ) - M (q.time l.castSucc)) =
      ∑ i, f i * (M (p.time i.succ) - M (p.time i.castSucc)) := by
  classical
  let Φ : ℝ → ℝ := fun t => ∑ i : Fin p.size,
    f i * (M (min t (p.time i.succ)) - M (min t (p.time i.castSucc)))
  have hstep : ∀ l : Fin q.size, f (index h l) * (M (q.time l.succ) - M (q.time l.castSucc)) =
      Φ (q.time l.succ) - Φ (q.time l.castSucc) := by
    intro l
    have hql : q.time l.castSucc ≤ q.time l.succ :=
      q.time_strictMono.monotone (Fin.castSucc_lt_succ).le
    have h1 := index_left h l
    have h2 := index_right h l
    simp only [Φ]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (index h l)]
    · rw [min_eq_left h2, min_eq_left (hql.trans h2), min_eq_right (h1.trans hql), min_eq_right h1]
      ring
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hi | hi
      · have h3 : p.time i.succ ≤ p.time (index h l).castSucc :=
          p.time_strictMono.monotone (Fin.succ_le_castSucc_iff.2 hi)
        have h4 : p.time i.castSucc ≤ p.time i.succ :=
          p.time_strictMono.monotone (Fin.castSucc_lt_succ).le
        rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
          min_eq_right (by linarith)]
        ring
      · have h3 : p.time (index h l).succ ≤ p.time i.castSucc :=
          p.time_strictMono.monotone (Fin.succ_le_castSucc_iff.2 hi)
        have h4 : p.time i.castSucc ≤ p.time i.succ :=
          p.time_strictMono.monotone (Fin.castSucc_lt_succ).le
        rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith),
          min_eq_left (by linarith)]
        ring
    · simp
  rw [Finset.sum_congr rfl fun l _ => hstep l, sum_fin_sub q.size fun l => Φ (q.time l), q.time_last,
    q.time_zero]
  simp only [Φ]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [min_eq_right (time_mem p _).2, min_eq_right (time_mem p _).2, min_eq_left (time_mem p _).1,
    min_eq_left (time_mem p _).1]
  ring

/-- The sum of the increments before a grid time is the value there minus the value at `0`. -/
theorem sum_before (p : Grid) (M : ℝ → ℝ) (m : Fin (p.size + 1)) :
    ∑ i : Fin p.size, (if p.time i.castSucc < p.time m then (1 : ℝ) else 0) *
      (M (p.time i.succ) - M (p.time i.castSucc)) = M (p.time m) - M 0 := by
  have hstep : ∀ i : Fin p.size, (if p.time i.castSucc < p.time m then (1 : ℝ) else 0) *
      (M (p.time i.succ) - M (p.time i.castSucc)) =
      M (min (p.time i.succ) (p.time m)) - M (min (p.time i.castSucc) (p.time m)) := by
    intro i
    split_ifs with h
    · have : p.time i.succ ≤ p.time m := p.time_strictMono.monotone
        (Fin.castSucc_lt_iff_succ_le.1 (p.time_strictMono.lt_iff_lt.1 h))
      rw [min_eq_left this, min_eq_left h.le, one_mul]
    · have h1 := not_lt.1 h
      have h2 : p.time i.castSucc ≤ p.time i.succ :=
        p.time_strictMono.monotone (Fin.castSucc_lt_succ).le
      rw [min_eq_right (h1.trans h2), min_eq_right h1]
      ring
  rw [Finset.sum_congr rfl fun i _ => hstep i,
    sum_fin_sub p.size fun i => M (min (p.time i) (p.time m)), p.time_last, p.time_zero,
    min_eq_right (time_mem p m).2, min_eq_left (time_mem p m).1]

end StepDensity

end ConditionalDriftTestPower
