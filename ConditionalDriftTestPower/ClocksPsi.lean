/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksMoments
public import ConditionalDriftTestPower.ClocksPsiRec
public import ConditionalDriftTestPower.ClocksSkellam
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The empirical cosine transform of the visit table

`Ψ_L(u) = 2^{-ℓ} ∑_w cos(u M_L(w))` follows the recursion of `(1 + (cos u - 1) 2^{-ℓ})^L` up to
small noise, so it is close to `exp((L / 2^ℓ)(cos u - 1))`, the characteristic function of the
Skellam law. Fourier inversion then gives the fraction of words visited with signed count `±j`.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks

open Finset
open scoped NNReal

/-- The empirical cosine transform `Ψ_L(u)` of the table: the real part of its empirical
characteristic function. -/
noncomputable def psi (s : ℕ → ℤˣ) (ℓ L : ℕ) (u : ℝ) : ℝ :=
  (∑ w, Real.cos (u * tab s ℓ L w)) / 2 ^ ℓ

/-- The fraction of words whose table entry has absolute value `j`. -/
noncomputable def jnd (s : ℕ → ℤˣ) (ℓ L j : ℕ) : ℝ :=
  (∑ w, if |tab s ℓ L w| = j then (1 : ℝ) else 0) / 2 ^ ℓ

variable {N : ℕ}

namespace Psi

theorem psi_eq_av (s : ℕ → ℤˣ) (ℓ L : ℕ) (u : ℝ) : psi s ℓ L u = av s ℓ L (cs u) := rfl

theorem jnd_eq_av (s : ℕ → ℤˣ) (ℓ L j : ℕ) :
    jnd s ℓ L j = av s ℓ L (fun x => if |x| = j then (1 : ℝ) else 0) := rfl

/-- `(1 + x)^L` is within `L x²` of `exp (L x)`, for `-1 ≤ x ≤ 0`. -/
theorem abs_pow_sub_exp_le {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 0) (L : ℕ) :
    |(1 + x) ^ L - Real.exp (L * x)| ≤ L * x ^ 2 := by
  rw [Real.exp_nat_mul]
  have he1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h1
  have h2 : |1 + x - Real.exp x| ≤ x ^ 2 := by
    rw [abs_sub_comm, ← sub_sub]
    exact Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨h0, by linarith⟩)
  have hm : max |1 + x| |Real.exp x| ≤ 1 :=
    max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith [Real.exp_pos x], he1⟩)
  calc _ ≤ |1 + x - Real.exp x| * L * max |1 + x| |Real.exp x| ^ (L - 1) := abs_pow_sub_pow_le _ _ _
    _ ≤ x ^ 2 * L * 1 := by
        gcongr
        exact pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) hm
    _ = _ := by ring

variable {N : ℕ}

/-- The bound for the partial sums of the errors in closed form. -/
theorem ev_err_sum_le' {ℓ L j : ℕ} (hℓ : 1 ≤ ℓ) (hL : L + ℓ ≤ N) (hj : j ≤ L) (u : ℝ) :
    ev N (fun s => |∑ i ∈ range j, err s ℓ u i|) ≤
      8 * (ℓ * L / (2 ^ ℓ) ^ 2) + 8 * (√(ℓ * L) / 2 ^ ℓ) := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h1 : √(2 * ℓ * (L * 2 ^ 2)) ≤ 3 * √(ℓ * L) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (zero_le_one.trans hl) hL0]
  have h2 : √(2 * (L : ℝ)) ≤ 2 * √(ℓ * L) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hl) hL0]
  refine (ev_err_sum_le (by omega) u).trans ?_
  calc _ ≤ (2 * (L * (2 * (ℓ / 2 ^ ℓ)) + √(2 * ℓ * (L * 2 ^ 2)) + L * (2 * (ℓ / 2 ^ ℓ))) +
        √(2 * L)) / 2 ^ ℓ := by gcongr
    _ ≤ (2 * (L * (2 * (ℓ / 2 ^ ℓ)) + 3 * √(ℓ * L) + L * (2 * (ℓ / 2 ^ ℓ))) +
        2 * √(ℓ * L)) / 2 ^ ℓ := by gcongr
    _ = _ := by
        field_simp
        ring

end Psi

open Psi

/-- `Ψ_L(u)` is close in mean to `exp((L / 2^ℓ)(cos u - 1))`, for `ℓ ≥ 1` and `L + ℓ ≤ N`. -/
theorem ev_psi_sub_exp_le {ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hL : L + ℓ ≤ N) (u : ℝ) :
    ev N (fun s => |psi s ℓ L u - Real.exp (L / 2 ^ ℓ * (Real.cos u - 1))|) ≤
      20 * (ℓ * L / (2 ^ ℓ) ^ 2 + √(ℓ * L) / 2 ^ ℓ) := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hD : (2 : ℝ) ≤ 2 ^ ℓ := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hℓ
  have hD0 : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hc1 := Real.neg_one_le_cos u
  have hc2 := Real.cos_le_one u
  have hx0 : -1 ≤ (Real.cos u - 1) / 2 ^ ℓ := by
    rw [le_div_iff₀ hD0]
    linarith
  have hx1 : (Real.cos u - 1) / 2 ^ ℓ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le
  have h1 := ev_gronwall (N := N) (r := 1 + (Real.cos u - 1) / 2 ^ ℓ) (by linarith) (by linarith)
    (fun L s => av s ℓ L (cs u)) (fun L s => err s ℓ u L) (fun L s => av_cs_succ s ℓ L u)
    (fun s => av_cs_zero s ℓ u) L fun j hj => ev_err_sum_le' hℓ hL hj u
  have h2 := abs_pow_sub_exp_le hx0 hx1 L
  rw [show (L : ℝ) * ((Real.cos u - 1) / 2 ^ ℓ) = L / 2 ^ ℓ * (Real.cos u - 1) by ring] at h2
  have h3 : (L : ℝ) * ((Real.cos u - 1) / 2 ^ ℓ) ^ 2 ≤ 4 * (ℓ * L / (2 ^ ℓ) ^ 2) := by
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h4 : (Real.cos u - 1) ^ 2 ≤ 4 := by nlinarith
    have h5 : (L : ℝ) ≤ ℓ * L := le_mul_of_one_le_left (Nat.cast_nonneg L) hl
    nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) L)]
  have h6 : (0 : ℝ) ≤ √(ℓ * L) / 2 ^ ℓ := by positivity
  calc _ ≤ ev N (fun s => |av s ℓ L (cs u) - (1 + (Real.cos u - 1) / 2 ^ ℓ) ^ L| +
        L * ((Real.cos u - 1) / 2 ^ ℓ) ^ 2) := ev_mono fun s =>
        (abs_sub_le _ _ _).trans (add_le_add le_rfl h2)
    _ ≤ _ := by
        rw [ev_add, ev_const]
        linarith

namespace Psi

theorem continuous_psi (s : ℕ → ℤˣ) (ℓ L : ℕ) : Continuous (psi s ℓ L) := by
  unfold psi
  fun_prop

/-- Fourier inversion for the table: the entries are integers. -/
theorem jnd_eq_integral (s : ℕ → ℤˣ) (ℓ L : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    jnd s ℓ L j = (∫ u in -Real.pi..Real.pi, psi s ℓ L u * Real.cos (j * u)) / Real.pi := by
  have h1 : ∀ w, ∫ u in -Real.pi..Real.pi, Real.cos (u * tab s ℓ L w) * Real.cos (j * u) =
      (if |tab s ℓ L w| = j then (1 : ℝ) else 0) * Real.pi := fun w => by
    obtain ⟨z, hz⟩ := tab_int s ℓ L w
    have e : |(z : ℝ)| = j ↔ z.natAbs = j := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      norm_cast
    simp only [hz, e]
    simp only [mul_comm _ (z : ℝ)]
    rw [integral_cos_mul_cos z hj]
    split_ifs <;> simp
  have h2 : ∀ u, psi s ℓ L u * Real.cos (j * u) =
      (2 ^ ℓ)⁻¹ * ∑ w, Real.cos (u * tab s ℓ L w) * Real.cos (j * u) := fun u => by
    rw [psi, ← sum_mul]
    ring
  simp only [h2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun w _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _]
  rw [sum_congr rfl fun w _ => h1 w, ← sum_mul, jnd]
  field_simp

/-- The average over sign strings commutes with the integral of continuous functions. -/
theorem ev_integral {a b : ℝ} (g : (ℕ → ℤˣ) → ℝ → ℝ) (hg : ∀ s, Continuous (g s)) :
    ev N (fun s => ∫ u in a..b, g s u) = ∫ u in a..b, ev N (fun s => g s u) := by
  simp only [ev]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum fun x _ =>
    (hg _).intervalIntegrable _ _]

theorem continuous_ev (g : (ℕ → ℤˣ) → ℝ → ℝ) (hg : ∀ s, Continuous (g s)) :
    Continuous fun u => ev N (fun s => g s u) := by
  simp only [ev]
  exact (continuous_finsetSum _ fun x _ => hg _).div_const _

end Psi

/-- The fraction of words with entry `±j` is close in mean to the Skellam probability, for
`ℓ ≥ 1`, `j ≥ 1` and `L + ℓ ≤ N`. -/
theorem ev_jnd_sub_skellam_le {ℓ L j : ℕ} (hℓ : 1 ≤ ℓ) (hj : 1 ≤ j) (hL : L + ℓ ≤ N) :
    ev N (fun s => |jnd s ℓ L j - skellamProb ((L : ℝ≥0) / 2 ^ ℓ) j|) ≤
      40 * (ℓ * L / (2 ^ ℓ) ^ 2 + √(ℓ * L) / 2 ^ ℓ) := by
  have hpi := Real.pi_pos
  have hle : -Real.pi ≤ Real.pi := by linarith
  set B : ℝ := ℓ * L / (2 ^ ℓ) ^ 2 + √(ℓ * L) / 2 ^ ℓ with hB
  set g : (ℕ → ℤˣ) → ℝ → ℝ := fun s u =>
    |psi s ℓ L u - Real.exp (L / 2 ^ ℓ * (Real.cos u - 1))| with hg
  have hgc : ∀ s, Continuous (g s) := fun s =>
    ((continuous_psi s ℓ L).sub (by fun_prop)).abs
  have h1 : ∀ s, |jnd s ℓ L j - skellamProb ((L : ℝ≥0) / 2 ^ ℓ) j| ≤
      Real.pi⁻¹ * ∫ u in -Real.pi..Real.pi, g s u := fun s => by
    have hy : (((L : ℝ≥0) / 2 ^ ℓ : ℝ≥0) : ℝ) = L / 2 ^ ℓ := by push_cast; rfl
    have hc : Continuous fun u => psi s ℓ L u * Real.cos (j * u) :=
      (continuous_psi s ℓ L).mul (by fun_prop)
    rw [jnd_eq_integral s ℓ L hj, skellamProb_eq _ hj, hy, ← sub_div,
      ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      abs_div, abs_of_pos hpi, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hpi).le
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    refine intervalIntegral.integral_mono_on hle ?_ ((hgc s).intervalIntegrable _ _) fun u _ => ?_
    · exact (hc.sub (by fun_prop)).abs.intervalIntegrable _ _
    · rw [← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  calc _ ≤ _ := ev_mono h1
    _ = Real.pi⁻¹ * ∫ u in -Real.pi..Real.pi, ev N (fun s => g s u) := by
        rw [ev_mul_left, ev_integral g hgc]
    _ ≤ Real.pi⁻¹ * ∫ _u in -Real.pi..Real.pi, 20 * B := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hpi).le
        exact intervalIntegral.integral_mono_on hle
          ((continuous_ev g hgc).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun u _ => ev_psi_sub_exp_le hℓ hL u
    _ = 40 * B := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
        ring

/-- Given the positions before `t`, the chance of `|V_t| = j` is the fraction of words of the
lagged table with entry `±j`, for `t + ℓ ≤ N`. -/
theorem ev_lagV_ind_cond {ℓ t j : ℕ} (h : t + ℓ ≤ N) (F : (ℕ → ℤˣ) → ℝ) (hF : Past t F) :
    ev N (fun s => F s * ((if |lagV s ℓ t| = j then (1 : ℝ) else 0) - jnd s ℓ (t - ℓ) j)) = 0 :=
  ev_lagV_cond h (fun x => if |x| = j then (1 : ℝ) else 0) F hF

/-- The number of steps with `|T_t| = j` among the first `T ≤ n` is close in mean to the sum of
the Skellam probabilities, for `ℓ ≥ 1`, `j ≥ 1` and `n + ℓ ≤ N`. -/
theorem ev_chan_count_le {ℓ n T j : ℕ} (hℓ : 1 ≤ ℓ) (hj : 1 ≤ j) (hT : T ≤ n) (hN : n + ℓ ≤ N) :
    ev N (fun s => |∑ t ∈ range T, (if |tT s ℓ t| = j then (1 : ℝ) else 0) -
      ∑ t ∈ range T, skellamProb (((t - ℓ : ℕ) : ℝ≥0) / 2 ^ ℓ) j|) ≤
      n * ℓ / 2 ^ ℓ + √(2 * ℓ * n) + n * (40 * (ℓ * n / (2 ^ ℓ) ^ 2 + √(ℓ * n) / 2 ^ ℓ)) := by
  set f : ℝ → ℝ := fun x => if |x| = j then (1 : ℝ) else 0 with hf
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => by
    simp only [hf]
    split_ifs <;> norm_num
  have hTn : (T : ℝ) ≤ n := by exact_mod_cast hT
  have b1 : ev N (fun s => |∑ t ∈ range T, (f (tT s ℓ t) - f (lagV s ℓ t))|) ≤
      T * (1 * (ℓ / 2 ^ ℓ)) :=
    ev_abs_sum_le T _ fun t ht => ev_near_le (by omega) f fun x y => by
      rw [abs_le]
      constructor <;> linarith [(hf01 x).1, (hf01 x).2, (hf01 y).1, (hf01 y).2]
  have b2 := ev_abs_centred_le (N := N) (ℓ := ℓ) (T := T) (by omega) f (C := 1) fun s t => by
    have h := av_mem s ℓ (t - ℓ) hf01
    rw [abs_le]
    constructor <;> linarith [(hf01 (lagV s ℓ t)).1, (hf01 (lagV s ℓ t)).2, h.1, h.2]
  have b3 : ev N (fun s => |∑ t ∈ range T, (av s ℓ (t - ℓ) f -
      skellamProb (((t - ℓ : ℕ) : ℝ≥0) / 2 ^ ℓ) j)|) ≤
      T * (40 * (ℓ * n / (2 ^ ℓ) ^ 2 + √(ℓ * n) / 2 ^ ℓ)) :=
    ev_abs_sum_le T _ fun t ht => by
      have hle : ((t - ℓ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : t - ℓ ≤ n)
      refine (ev_jnd_sub_skellam_le hℓ hj (by omega)).trans ?_
      gcongr
  calc _ = ev N (fun s => |(∑ t ∈ range T, (f (tT s ℓ t) - f (lagV s ℓ t)) +
        ∑ t ∈ range T, (f (lagV s ℓ t) - av s ℓ (t - ℓ) f)) +
        ∑ t ∈ range T, (av s ℓ (t - ℓ) f - skellamProb (((t - ℓ : ℕ) : ℝ≥0) / 2 ^ ℓ) j)|) :=
        ev_congr fun s => by
          rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
          congr 1
          exact sum_congr rfl fun t _ => by ring
    _ ≤ _ := (ev_abs_add_le _ _).trans (add_le_add_left (ev_abs_add_le _ _) _)
    _ ≤ T * (1 * (ℓ / 2 ^ ℓ)) + √(2 * ℓ * (T * 1 ^ 2)) +
        T * (40 * (ℓ * n / (2 ^ ℓ) ^ 2 + √(ℓ * n) / 2 ^ ℓ)) := add_le_add (add_le_add b1 b2) b3
    _ ≤ _ := by
        rw [one_mul, one_pow, mul_one, mul_div_assoc (n : ℝ)]
        gcongr

end ConditionalDriftTestPower.Clocks
