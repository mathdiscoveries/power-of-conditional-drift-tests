/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Kernels
public import ConditionalDriftTestPower.Eval
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The conditional sign mean

Under the alternative at strength `τ < √h` the conditional mean of the next sign is
`θ tanh(T_t artanh θ)`, where `T_t` is the signed count of the earlier visits to the current word.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {R : Set ℝ} {m n : ℕ}

theorem ratio_eq_tanh {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (T : ℤ) :
    ratio θ T = Real.tanh (T * Real.artanh θ) := by
  have ho := odds_pos h0 h1
  set y : ℝ := T * Real.artanh θ with hy
  have e : ((1 + θ) / (1 - θ)) ^ T = Real.exp y * Real.exp y := by
    rw [← Real.exp_add, hy, Real.artanh_eq_half_log ⟨by linarith, h1.le⟩, ← Real.rpow_intCast,
      Real.rpow_def_of_pos ho]
    congr 1; ring
  have hp := Real.exp_pos y
  rw [ratio, e, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp

theorem wordScore_eq (t : Fin n) (ω : Record R m n) :
    wordScore t ω = (wordSum (lineSign ω) m t : ℝ) := by
  have h := sum_ite_lt t.2.le fun i =>
    if Matches (lineSign ω) m i t then (((lineSign ω (i + m) : ℤˣ) : ℤ) : ℝ) else 0
  rw [Finset.sum_range] at h
  rw [wordScore, wordSum, Finset.sum_filter]
  push_cast
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : recordWord ω i = recordWord ω t ↔ Matches (lineSign ω) m i t :=
    ⟨fun h k hk => congrFun h ⟨k, hk⟩, fun h => funext fun k => h k.1 k.2⟩
  rw [lineSign_step]
  by_cases h1 : i < t <;> by_cases h2 : Matches (lineSign ω) m i t
  · simp [h1, h2, e, signValue]
  · simp [h1, h2, e]
  · simp [h1, h2, e]
  · simp [h1, h2, e]

theorem noiseMean_of_le {τ : ℝ≥0} (h : (τ : ℝ) ≤ √(pairClock m n)) :
    noiseMean m n τ = √(τ / √(pairClock m n)) := by rw [noiseMean, min_eq_left h]

/-- The conditional sign mean at strengths `τ < √h`, for every magnitude law. -/
theorem signDrift_ae_tanh (ν : Measure R) [IsProbabilityMeasure ν] {τ : ℝ≥0}
    (hτ : (τ : ℝ) < √(pairClock m n)) (t : Fin n) :
    signDrift (m := m) ν τ t =ᵐ[alternativeLaw m n ν τ] fun ω =>
      √(τ / √(pairClock m n)) * Real.tanh (wordScore t ω * Real.artanh √(τ / √(pairClock m n))) := by
  have hpos : 0 < √(pairClock m n) := τ.2.trans_lt hτ
  have h1 : √((τ : ℝ) / √(pairClock m n)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hpos]; exact hτ
  refine (signDrift_ae ν τ t).trans (ae_of_all _ fun ω => ?_)
  show drift _ _ _ = √(τ / √(pairClock m n)) *
    Real.tanh (wordScore t ω * Real.artanh √(τ / √(pairClock m n)))
  rw [noiseMean_of_le hτ.le, drift_eq_likStep (Real.sqrt_nonneg _) h1, likStep,
    ratio_eq_tanh (Real.sqrt_nonneg _) h1, wordScore_eq]

/-- **The conditional sign mean.** For every design, every `0 ≤ τ < √h` and every time `t`, almost
surely under the alternative at strength `τ`, `d_t = θ tanh(T_t artanh θ)` with
`θ = (τ / √h)^{1/2}`. Here `T_t` is the sum of the earlier signs that followed the current word. -/
theorem sign_drift_formula (d : WordDesign) (τ : ℝ≥0) (hτ : (τ : ℝ) < √d.h) (t : Fin d.n) :
    signDrift (m := d.m) d.law τ t =ᵐ[alternativeLaw d.m d.n d.law τ] fun ω =>
      √(τ / √d.h) * Real.tanh (wordScore t ω * Real.artanh √(τ / √d.h)) := by
  have := d.prob
  exact signDrift_ae_tanh d.law hτ t

end ConditionalDriftTestPower
