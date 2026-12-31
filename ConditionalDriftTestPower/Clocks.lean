/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksFinal
public import ConditionalDriftTestPower.ClocksFair

/-!
# The channel clocks of the fair record
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {lam : ℝ≥0∞}
  {R : ι → Set ℝ}

namespace Clocks.Main

open Clocks

theorem score_eq {R : Set ℝ} {m n : ℕ} (ω : Record R m n) (t : ℕ) :
    score ω t = tT (lineSign ω) m t / √(pairClock m n) := by
  rw [score, wordSum_eq]

theorem score_sq {R : Set ℝ} {m n : ℕ} (ω : Record R m n) (t : ℕ) :
    score ω t ^ 2 = tT (lineSign ω) m t ^ 2 / pairClock m n := by
  rw [score_eq, div_pow, Real.sq_sqrt (pairClock_nonneg m n)]

theorem score_four {R : Set ℝ} {m n : ℕ} (ω : Record R m n) (t : ℕ) :
    score ω t ^ 4 = tT (lineSign ω) m t ^ 4 / pairClock m n ^ 2 := by
  rw [score_eq, div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul,
    Real.sq_sqrt (pairClock_nonneg m n)]

theorem abs_score {R : Set ℝ} {m n : ℕ} (ω : Record R m n) (t : ℕ) :
    |score ω t| = |tT (lineSign ω) m t| / √(pairClock m n) := by
  rw [score_eq, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem chanScore_top {R : Set ℝ} {m n : ℕ} (j : ℕ) (ω : Record R m n) (t : ℕ) :
    chanScore ⊤ j ω t = score ω t := by
  unfold chanScore
  rw [ite_eq_left (show Sel ⊤ j _ from Or.inl rfl)]

theorem chanScore_sq {R : Set ℝ} {m n : ℕ} (htop : lam ≠ ⊤) (j : ℕ) (ω : Record R m n) (t : ℕ) :
    chanScore lam j ω t ^ 2 =
      (j : ℝ) ^ 2 * (if |tT (lineSign ω) m t| = j then 1 else 0) / pairClock m n := by
  have e : |tT (lineSign ω) m t| = (((wordSum (lineSign ω) m t).natAbs : ℕ) : ℝ) := by
    rw [← wordSum_eq, Nat.cast_natAbs, Int.cast_abs]
  unfold chanScore Sel
  by_cases hz : (wordSum (lineSign ω) m t).natAbs = j
  · rw [ite_eq_left (Or.inr hz), ite_eq_left (by rw [e, hz]), mul_one, score_sq, ← sq_abs, e, hz]
  · rw [ite_eq_right (by rintro (h | h); exacts [htop h, hz h]),
      ite_eq_right (by rw [e]; exact_mod_cast hz)]
    simp

end Clocks.Main

open Clocks Clocks.Main

/-- The total clock converges in mean to `x²`: for a regime `h` along `l`, any magnitude laws
`νs` and `0 ≤ x ≤ 1`. -/
theorem tendsto_totalClock (h : ClockRegime l m n lam) (νs : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (νs i)]
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => ∫ ω, |(∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊, score ω t ^ 2) - x ^ 2|
      ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0) := by
  have e : ∀ i, ∫ ω, |(∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊, score ω t ^ 2) - x ^ 2|
      ∂fairLaw (m i) (n i) (νs i) = ev (m i + n i) (fun s => |∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊,
        tT s (m i) t ^ 2 / pairClock (m i) (n i) - x ^ 2|) := fun i => by
    rw [← integral_fairLaw (m i) (n i) (νs i)]
    simp only [score_sq]
  simp only [e]
  exact Final.tendsto_ev_total h hx

/-- The clock of each channel converges in mean, at each fraction `x` of the record: for a regime
`h` along `l`, any magnitude laws `νs`, any channel `j` and `0 ≤ x ≤ 1`. -/
theorem tendsto_chanClock (h : ClockRegime l m n lam) (νs : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (νs i)] (j : Channel lam)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => ∫ ω, |(∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊, chanScore lam j.1 ω t ^ 2) -
      (clock lam j.1 x : ℝ)| ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0) := by
  rcases j with ⟨j, hj1, hj2⟩
  by_cases htop : lam = ⊤
  · subst htop
    simp only [chanScore_top, clock_endpoint (Or.inr rfl)]
    exact tendsto_totalClock h νs hx
  have e : ∀ i, ∫ ω, |(∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊, chanScore lam j ω t ^ 2) -
      (clock lam j x : ℝ)| ∂fairLaw (m i) (n i) (νs i) =
      ev (m i + n i) (fun s => |∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊,
        (j : ℝ) ^ 2 * (if |tT s (m i) t| = j then (1 : ℝ) else 0) / pairClock (m i) (n i) -
          (clock lam j x : ℝ)|) := fun i => by
    rw [← integral_fairLaw (m i) (n i) (νs i)]
    simp only [chanScore_sq htop]
  simp only [e]
  by_cases h0 : lam = 0
  · subst h0
    obtain rfl : j = 1 := hj2 (Or.inl rfl)
    simp only [clock_endpoint (Or.inl rfl), Nat.cast_one, one_pow, one_mul]
    exact Final.tendsto_ev_sparse_chan h hx
  · exact Final.tendsto_ev_chan h h0 htop hj1 hx

/-- `√h ∑ E a_t⁴ → 0`, for a regime `h` along `l` and any magnitude laws `νs`. -/
theorem tendsto_fourth (h : ClockRegime l m n lam) (νs : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (νs i)] :
    Tendsto (fun i => √(pairClock (m i) (n i)) *
      ∑ t ∈ Finset.range (n i), ∫ ω, score ω t ^ 4 ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0) := by
  have e : ∀ i, ∑ t ∈ Finset.range (n i), ∫ ω, score ω t ^ 4 ∂fairLaw (m i) (n i) (νs i) =
      (∑ t ∈ Finset.range (n i), ev (m i + n i) (fun s => tT s (m i) t ^ 4)) /
        pairClock (m i) (n i) ^ 2 := fun i => by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ev_div, ← integral_fairLaw (m i) (n i) (νs i)]
    simp only [score_four]
  simp only [e]
  refine squeeze_zero' ((Final.eventually_pos h).mono fun i hi => ?_)
    ((Final.eventually_pos h).mono fun i hi => ?_) (tendsto_bound_fourth h)
  · exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (Finset.sum_nonneg fun t _ =>
      ev_nonneg fun s => by positivity) (by positivity))
  · have hs : √(pairClock (m i) (n i)) * √(pairClock (m i) (n i)) = pairClock (m i) (n i) :=
      Real.mul_self_sqrt hi.le
    have hsp : 0 < √(pairClock (m i) (n i)) := Real.sqrt_pos.2 hi
    have hb := sum_ev_tT_four_le (N := m i + n i) (ℓ := m i) (n := n i) (by omega)
    have e2 : √(pairClock (m i) (n i)) *
        ((∑ t ∈ Finset.range (n i), ev (m i + n i) (fun s => tT s (m i) t ^ 4)) /
          pairClock (m i) (n i) ^ 2) =
        (∑ t ∈ Finset.range (n i), ev (m i + n i) (fun s => tT s (m i) t ^ 4)) /
          (pairClock (m i) (n i) * √(pairClock (m i) (n i))) := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
      calc _ = (∑ t ∈ Finset.range (n i), ev (m i + n i) (fun s => tT s (m i) t ^ 4)) *
            (√(pairClock (m i) (n i)) * √(pairClock (m i) (n i))) * pairClock (m i) (n i) := by
            ring
        _ = _ := by rw [hs]; ring
    rw [e2]
    exact div_le_div_of_nonneg_right hb (by positivity)

/-- The scores of the first `√n` steps are negligible: for a regime `h` along `l` and any
magnitude laws `νs`. -/
theorem tendsto_early (h : ClockRegime l m n lam) (νs : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (νs i)] :
    Tendsto (fun i => ∑ t ∈ Finset.range (Nat.sqrt (n i)),
      ∫ ω, score ω t ^ 2 ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0) := by
  have e : ∀ i, ∑ t ∈ Finset.range (Nat.sqrt (n i)), ∫ ω, score ω t ^ 2 ∂fairLaw (m i) (n i) (νs i) =
      (∑ t ∈ Finset.range (Nat.sqrt (n i)), ev (m i + n i) (fun s => tT s (m i) t ^ 2)) /
        pairClock (m i) (n i) := fun i => by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ev_div, ← integral_fairLaw (m i) (n i) (νs i)]
    simp only [score_sq]
  simp only [e]
  refine squeeze_zero' ((Final.eventually_pos h).mono fun i hi => ?_)
    ((Final.eventually_pos h).mono fun i hi => ?_) (tendsto_bound_early h)
  · exact div_nonneg (Finset.sum_nonneg fun t _ => ev_nonneg fun s => by positivity) hi.le
  · exact div_le_div_of_nonneg_right (sum_ev_tT_sq_le (N := m i + n i) (ℓ := m i)
      (T := Nat.sqrt (n i)) (by have := Nat.sqrt_le_self (n i); omega)) hi.le

/-- At infinite density `h^{-1/2} ∑ E |a_t| → 0`: for a regime `h` along `l` with `λ = ∞` and
any magnitude laws `νs`. -/
theorem tendsto_dense_cost (h : ClockRegime l m n ⊤) (νs : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (νs i)] :
    Tendsto (fun i => (√(pairClock (m i) (n i)))⁻¹ * ∑ t ∈ Finset.range (n i),
      ∫ ω, |score ω t| ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0) := by
  have e : ∀ i, ∑ t ∈ Finset.range (n i), ∫ ω, |score ω t| ∂fairLaw (m i) (n i) (νs i) =
      (∑ t ∈ Finset.range (n i), ev (m i + n i) (fun s => |tT s (m i) t|)) /
        √(pairClock (m i) (n i)) := fun i => by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ev_div, ← integral_fairLaw (m i) (n i) (νs i)]
    simp only [abs_score]
  simp only [e]
  refine squeeze_zero' ((Final.eventually_pos h).mono fun i hi => ?_)
    ((Final.eventually_pos h).mono fun i hi => ?_) (tendsto_bound_cost h)
  · exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (div_nonneg (Finset.sum_nonneg
      fun t _ => ev_nonneg fun s => abs_nonneg _) (Real.sqrt_nonneg _))
  · have hs : √(pairClock (m i) (n i)) * √(pairClock (m i) (n i)) = pairClock (m i) (n i) :=
      Real.mul_self_sqrt hi.le
    have hsp : 0 < √(pairClock (m i) (n i)) := Real.sqrt_pos.2 hi
    have e2 : (√(pairClock (m i) (n i)))⁻¹ *
        ((∑ t ∈ Finset.range (n i), ev (m i + n i) (fun s => |tT s (m i) t|)) /
          √(pairClock (m i) (n i))) =
        (∑ t ∈ Finset.range (n i), ev (m i + n i) (fun s => |tT s (m i) t|)) /
          pairClock (m i) (n i) := by
      rw [inv_mul_eq_div, div_div, hs]
    rw [e2]
    exact div_le_div_of_nonneg_right (sum_ev_abs_tT_le (N := m i + n i) (ℓ := m i) (n := n i)
      (by omega)) hi.le

/-- `min(n, h) ∑ E a_t⁴ ≤ 4000` eventually, for a regime `h` along `l` and any magnitude laws `νs`. -/
theorem eventually_min_mul_fourth_le (h : ClockRegime l m n lam) (νs : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (νs i)] :
    ∀ᶠ i in l, min (n i : ℝ) (pairClock (m i) (n i)) *
      ∑ t ∈ Finset.range (n i), ∫ ω, score ω t ^ 4 ∂fairLaw (m i) (n i) (νs i) ≤ 4000 := by
  have hpoly : ∀ᶠ i in l, ((m i : ℝ) ^ 2 + (m i : ℝ) ^ 4) ≤ n i := by
    have h1 : ∀ᶠ k : ℕ in atTop, ((k : ℝ) ^ 2 + (k : ℝ) ^ 4) ^ 2 ≤ 2 ^ k := by
      have a := (tendsto_pow_const_div_const_pow_of_one_lt 4 (one_lt_two (α := ℝ)))
      have b := (tendsto_pow_const_div_const_pow_of_one_lt 6 (one_lt_two (α := ℝ)))
      have c := (tendsto_pow_const_div_const_pow_of_one_lt 8 (one_lt_two (α := ℝ)))
      have e := ((a.add (b.const_mul 2)).add c).eventually_lt_const
        (show (0 : ℝ) + 2 * 0 + 0 < 1 by norm_num)
      filter_upwards [e] with k hk
      have hp : (0 : ℝ) < 2 ^ k := by positivity
      have : ((k : ℝ) ^ 4 + 2 * (k : ℝ) ^ 6 + (k : ℝ) ^ 8) / 2 ^ k < 1 := by
        rw [add_div, add_div, mul_div_assoc]; exact hk
      rw [div_lt_one hp] at this
      nlinarith
    filter_upwards [h.words.eventually h1, h.clock.eventually_ge_atTop 1] with i a b
    have hp : (0 : ℝ) < 2 * 2 ^ m i := by positivity
    rw [pairClock, le_div_iff₀ hp] at b
    have hn : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
    exact le_of_sq_le_sq (by nlinarith) hn
  filter_upwards [hpoly, Final.eventually_pos h, h.length.eventually_ge_atTop 2] with i hp hi hn
  have e : ∑ t ∈ Finset.range (n i), ∫ ω, score ω t ^ 4 ∂fairLaw (m i) (n i) (νs i) =
      (∑ t ∈ Finset.range (n i), ev (m i + n i) (fun s => tT s (m i) t ^ 4)) /
        pairClock (m i) (n i) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ev_div, ← integral_fairLaw (m i) (n i) (νs i)]
    simp only [score_four]
  have hb := sum_ev_tT_four_le (N := m i + n i) (ℓ := m i) (n := n i) (by omega)
  have hn2 : (2 : ℝ) ≤ n i := by exact_mod_cast hn
  set D : ℝ := 2 ^ m i with hD
  have hD0 : 0 < D := by positivity
  set N : ℝ := (n i : ℝ) with hN
  set c := pairClock (m i) (n i) with hc
  have hc4 : N ^ 2 ≤ 4 * D * c := by
    rw [hc, pairClock, ← hN, ← hD]
    field_simp
    nlinarith
  have hc2 : 2 * D * c ≤ N ^ 2 := by
    rw [hc, pairClock, ← hN, ← hD]
    field_simp
    nlinarith
  have m2 : 0 ≤ (m i : ℝ) ^ 2 := by positivity
  have m4 : 0 ≤ (m i : ℝ) ^ 4 := by positivity
  have hb' : N * (8 * ((N + 12 * N * (N + (m i : ℝ) ^ 2) / D) / D) + 8 * (m i : ℝ) ^ 4 / D) ≤
      16 * (N ^ 2 / D) + 192 * (N ^ 3 / D ^ 2) := by
    have e1 : N * (8 * ((N + 12 * N * (N + (m i : ℝ) ^ 2) / D) / D) + 8 * (m i : ℝ) ^ 4 / D) =
        (8 * N ^ 2 + 8 * N * (m i : ℝ) ^ 4) / D + 96 * N ^ 2 * (N + (m i : ℝ) ^ 2) / D ^ 2 := by
      field_simp; ring
    have e2 : 16 * (N ^ 2 / D) + 192 * (N ^ 3 / D ^ 2) =
        (16 * N ^ 2) / D + 192 * N ^ 3 / D ^ 2 := by ring
    rw [e1, e2]
    refine add_le_add (div_le_div_of_nonneg_right ?_ hD0.le)
      (div_le_div_of_nonneg_right ?_ (by positivity))
    · nlinarith
    · have : N ^ 2 * (N + (m i : ℝ) ^ 2) ≤ N ^ 2 * (2 * N) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
  have hsum := hb.trans hb'
  have hmin0 : 0 ≤ min N c := le_min (by linarith) hi.le
  have k1 : N ^ 2 / D ≤ 4 * c := by rw [div_le_iff₀ hD0]; linarith
  have k2 : N * (N ^ 3 / D ^ 2) ≤ 16 * c ^ 2 := by
    have : N * (N ^ 3 / D ^ 2) = (N ^ 2 / D) ^ 2 := by field_simp
    rw [this]
    calc _ ≤ (4 * c) ^ 2 := pow_le_pow_left₀ (by positivity) k1 2
      _ = _ := by ring
  have hN0 : 0 ≤ N := by linarith
  rw [e, mul_div_assoc', div_le_iff₀ (by positivity)]
  calc _ ≤ min N c * (16 * (N ^ 2 / D) + 192 * (N ^ 3 / D ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hmin0
    _ = 16 * (min N c * (N ^ 2 / D)) + 192 * (min N c * (N ^ 3 / D ^ 2)) := by ring
    _ ≤ 16 * (c * (4 * c)) + 192 * (16 * c ^ 2) := by
        have a1 : min N c * (N ^ 2 / D) ≤ c * (4 * c) :=
          mul_le_mul (min_le_right _ _) k1 (by positivity) hi.le
        have a2 : min N c * (N ^ 3 / D ^ 2) ≤ 16 * c ^ 2 :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans k2
        linarith
    _ ≤ 4000 * c ^ 2 := by nlinarith [sq_nonneg c]

end ConditionalDriftTestPower
