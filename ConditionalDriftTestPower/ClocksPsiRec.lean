/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksPsiAvg
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The noisy recursion of the empirical cosine transform

The average of `cos(u ·)` over the table is multiplied by `1 + (cos u - 1) / 2^ℓ` at each step, up
to an error whose partial sums are small in mean. A discrete Gronwall argument bounds the distance
to the noiseless recursion.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks.Psi

open Finset

/-- The function `x ↦ cos (u x)`. -/
noncomputable def cs (u : ℝ) : ℝ → ℝ := fun x => Real.cos (u * x)

theorem cs_mem (u x : ℝ) : -1 ≤ cs u x ∧ cs u x ≤ 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem abs_cs_sub_le (u x y : ℝ) : |cs u x - cs u y| ≤ 2 := by
  have h1 := cs_mem u x
  have h2 := cs_mem u y
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_cs_sub_av_le (u x : ℝ) (s : ℕ → ℤˣ) (ℓ L : ℕ) : |cs u x - av s ℓ L (cs u)| ≤ 2 := by
  have h1 := cs_mem u x
  have h2 := av_mem s ℓ L (cs_mem u)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The error of one step of the recursion. -/
noncomputable def err (s : ℕ → ℤˣ) (ℓ : ℕ) (u : ℝ) (L : ℕ) : ℝ :=
  ((Real.cos u - 1) * (cs u (tT s ℓ L) - av s ℓ L (cs u)) -
    Real.sin u * (Real.sin (u * tT s ℓ L) * sg s (L + ℓ))) / 2 ^ ℓ

theorem cs_add_sg (s : ℕ → ℤˣ) (p : ℕ) (u x : ℝ) :
    cs u (x + sg s p) = Real.cos u * cs u x - Real.sin u * (Real.sin (u * x) * sg s p) := by
  simp only [cs, sg]
  rcases Int.units_eq_one_or (s p) with h | h <;> rw [h]
  · rw [mul_add, Real.cos_add]
    simp
    ring
  · rw [mul_add, Real.cos_add]
    simp
    ring

theorem av_cs_succ (s : ℕ → ℤˣ) (ℓ L : ℕ) (u : ℝ) :
    av s ℓ (L + 1) (cs u) =
      (1 + (Real.cos u - 1) / 2 ^ ℓ) * av s ℓ L (cs u) + err s ℓ u L := by
  rw [av_succ, cs_add_sg, err]
  ring

theorem av_cs_zero (s : ℕ → ℤˣ) (ℓ : ℕ) (u : ℝ) : av s ℓ 0 (cs u) = 1 := by
  simp [av, tab_zero, cs]

variable {N : ℕ}

theorem ev_abs_add_le (F G : (ℕ → ℤˣ) → ℝ) :
    ev N (fun s => |F s + G s|) ≤ ev N (fun s => |F s|) + ev N (fun s => |G s|) := by
  rw [← ev_add]
  exact ev_mono fun s => abs_add_le _ _

theorem ev_abs_sum_le (T : ℕ) (F : ℕ → (ℕ → ℤˣ) → ℝ) {B : ℝ}
    (h : ∀ t < T, ev N (fun s => |F t s|) ≤ B) :
    ev N (fun s => |∑ t ∈ range T, F t s|) ≤ T * B := by
  calc _ ≤ ev N (fun s => ∑ t ∈ range T, |F t s|) := ev_mono fun s => abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ range T, ev N (fun s => |F t s|) := ev_sum _ _
    _ ≤ ∑ _t ∈ range T, B := sum_le_sum fun t ht => h t (mem_range.1 ht)
    _ = _ := by simp

/-- Discrete Gronwall in mean: if `Ψ_0 = 1`, `Ψ_{j+1} = r Ψ_j + e_j` with `0 ≤ r ≤ 1`, and all
partial sums of the errors up to `L` have mean absolute value at most `B`, then `Ψ_L` is within
`2 B` of `r^L` in mean. -/
theorem ev_gronwall {r B : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (P e : ℕ → (ℕ → ℤˣ) → ℝ)
    (hP : ∀ L s, P (L + 1) s = r * P L s + e L s) (hP0 : ∀ s, P 0 s = 1) (L : ℕ)
    (hB : ∀ j ≤ L, ev N (fun s => |∑ i ∈ range j, e i s|) ≤ B) :
    ev N (fun s => |P L s - r ^ L|) ≤ 2 * B := by
  have hB0 : 0 ≤ B := (ev_nonneg fun s => abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  have h : ∀ j ≤ L, ev N (fun s => |P j s - r ^ j - ∑ i ∈ range j, e i s|) ≤ B := by
    intro j
    induction j with
    | zero => simpa [hP0, ev_const] using hB0
    | succ j ih =>
      intro hj
      have e1 : ∀ s, P (j + 1) s - r ^ (j + 1) - ∑ i ∈ range (j + 1), e i s =
          r * (P j s - r ^ j - ∑ i ∈ range j, e i s) + (r - 1) * ∑ i ∈ range j, e i s :=
        fun s => by rw [hP, sum_range_succ]; ring
      calc _ = _ := ev_congr fun s => congrArg abs (e1 s)
        _ ≤ _ := ev_abs_add_le _ _
        _ = r * ev N (fun s => |P j s - r ^ j - ∑ i ∈ range j, e i s|) +
            (1 - r) * ev N (fun s => |∑ i ∈ range j, e i s|) := by
          rw [← ev_mul_left, ← ev_mul_left]
          congr 1
          · exact ev_congr fun s => by rw [abs_mul, abs_of_nonneg h0]
          · exact ev_congr fun s => by
              rw [abs_mul, abs_of_nonpos (by linarith : r - 1 ≤ 0), neg_sub]
        _ ≤ r * B + (1 - r) * B := add_le_add
            (mul_le_mul_of_nonneg_left (ih (by omega)) h0)
            (mul_le_mul_of_nonneg_left (hB j (by omega)) (by linarith))
        _ = B := by ring
  calc _ = ev N (fun s => |(P L s - r ^ L - ∑ i ∈ range L, e i s) + ∑ i ∈ range L, e i s|) :=
        ev_congr fun s => by rw [sub_add_cancel]
    _ ≤ _ := ev_abs_add_le _ _
    _ ≤ B + B := add_le_add (h L le_rfl) (hB L le_rfl)
    _ = 2 * B := by ring

/-- The martingale part of the errors has mean absolute value at most `√(2 L)`. -/
theorem ev_mart_le {ℓ L : ℕ} (hL : L + ℓ ≤ N) (u : ℝ) :
    ev N (fun s => |∑ i ∈ range L, Real.sin (u * tT s ℓ i) * sg s (i + ℓ)|) ≤ √(2 * L) := by
  refine (ev_abs_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
  refine (ev_sq_sum_le 1 L (fun i s => Real.sin (u * tT s ℓ i) * sg s (i + ℓ)) ?_).trans ?_
  · intro t t' _ ht' htt
    rw [ev_congr fun s => (mul_assoc _ _ _).symm]
    refine ev_fresh_sg (by omega) (fun s => Real.sin (u * tT s ℓ t) * sg s (t + ℓ) *
      Real.sin (u * tT s ℓ t')) fun s s' hs => ?_
    have e1 := (past_tT (L := t) (ℓ := ℓ) le_rfl).mono (show t + ℓ ≤ t' + ℓ by omega) s s' hs
    have e2 := past_tT (L := t') (ℓ := ℓ) le_rfl s s' hs
    beta_reduce at e1 e2 ⊢
    rw [e1, e2, sg, sg, hs (t + ℓ) (by omega)]
  · calc _ ≤ 2 * ((1 : ℕ) : ℝ) * ∑ _t ∈ range L, (1 : ℝ) := by
          gcongr with t
          rw [← ev_const (N := N) 1]
          exact ev_mono fun s => by
            rw [mul_pow, sg_sq, mul_one]
            exact Real.sin_sq_le_one _
      _ = _ := by simp

/-- The partial sums of the errors are small in mean, for `L + ℓ ≤ N`. -/
theorem ev_err_sum_le {ℓ L : ℕ} (hL : L + ℓ ≤ N) (u : ℝ) :
    ev N (fun s => |∑ i ∈ range L, err s ℓ u i|) ≤
      (2 * (L * (2 * (ℓ / 2 ^ ℓ)) + √(2 * ℓ * (L * 2 ^ 2)) + L * (2 * (ℓ / 2 ^ ℓ))) +
        √(2 * L)) / 2 ^ ℓ := by
  have e : ∀ s, ∑ i ∈ range L, err s ℓ u i =
      (2 ^ ℓ)⁻¹ * ((Real.cos u - 1) * ((∑ i ∈ range L, (cs u (tT s ℓ i) - cs u (lagV s ℓ i)) +
        ∑ i ∈ range L, (cs u (lagV s ℓ i) - av s ℓ (i - ℓ) (cs u))) +
        ∑ i ∈ range L, (av s ℓ (i - ℓ) (cs u) - av s ℓ i (cs u))) +
      (-Real.sin u) * ∑ i ∈ range L, Real.sin (u * tT s ℓ i) * sg s (i + ℓ)) := fun s => by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [err]
    ring
  have hc : |Real.cos u - 1| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_cos u, Real.cos_le_one u]
  have hs : |-Real.sin u| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one u
  have hD : (0 : ℝ) < 2 ^ ℓ := by positivity
  have b1 : ev N (fun s => |∑ i ∈ range L, (cs u (tT s ℓ i) - cs u (lagV s ℓ i))|) ≤
      L * (2 * (ℓ / 2 ^ ℓ)) :=
    ev_abs_sum_le L _ fun t ht => ev_near_le (by omega) (cs u) (abs_cs_sub_le u)
  have b2 := ev_abs_centred_le hL (cs u) fun s t => abs_cs_sub_av_le u (lagV s ℓ t) s ℓ (t - ℓ)
  have b3 : ev N (fun s => |∑ i ∈ range L, (av s ℓ (i - ℓ) (cs u) - av s ℓ i (cs u))|) ≤
      L * (2 * (ℓ / 2 ^ ℓ)) :=
    ev_abs_sum_le L _ fun t _ => by
      refine (ev_mono fun s => abs_av_lag_sub_le s ℓ t (cs u) (abs_cs_sub_le u)).trans ?_
      rw [ev_const]
  have b4 := ev_mart_le hL u
  calc _ ≤ ev N (fun s => (2 ^ ℓ)⁻¹ * (2 *
        ((|∑ i ∈ range L, (cs u (tT s ℓ i) - cs u (lagV s ℓ i))| +
        |∑ i ∈ range L, (cs u (lagV s ℓ i) - av s ℓ (i - ℓ) (cs u))|) +
        |∑ i ∈ range L, (av s ℓ (i - ℓ) (cs u) - av s ℓ i (cs u))|) +
        |∑ i ∈ range L, Real.sin (u * tT s ℓ i) * sg s (i + ℓ)|)) := ev_mono fun s => by
        rw [e, abs_mul, abs_of_pos (inv_pos.2 hD)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
          (inv_pos.2 hD).le
        · rw [abs_mul]
          exact mul_le_mul hc ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _))
            (abs_nonneg _) (by norm_num)
        · rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hs
    _ ≤ _ := by
        rw [ev_mul_left, ev_add, ev_mul_left, ev_add, ev_add, ← div_eq_inv_mul]
        gcongr

end ConditionalDriftTestPower.Clocks.Psi
