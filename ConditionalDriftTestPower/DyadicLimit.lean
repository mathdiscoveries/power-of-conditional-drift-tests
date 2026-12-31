/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Continuous limits along dyadic times

Suppose that, for all large `n`, the values of a function at neighbouring times of the grid of mesh
`2^{-n}` in `[0, n]` differ by at most `(9/10)^n`. Then its values at the last grid times at or
before `t` converge, and the limit is a continuous function of `t ≥ 0`.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open Filter Topology
open scoped NNReal

/-- The last dyadic time of level `n` at or before `t`. -/
noncomputable def dyadicBefore (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

/-- Suppose that, for all `n ≥ n₀`, the values of `x` at neighbouring times of the grid of mesh
`2^{-n}` in `[0, n]` differ by at most `(9/10)^n`. Then the values of `x` at the last grid times at
or before `t` converge, and the limit is a continuous function of `t ≥ 0`. -/
theorem dyadic_limit {x : ℝ≥0 → ℝ} {n₀ : ℕ}
    (H : ∀ n ≥ n₀, ∀ k < n * 2 ^ n,
      |x (((k : ℝ≥0) + 1) / 2 ^ n) - x ((k : ℝ≥0) / 2 ^ n)| ≤ (9 / 10 : ℝ) ^ n) :
    (∀ t, Tendsto (fun n => x (dyadicBefore n t)) atTop
      (𝓝 (limsup (fun n => x (dyadicBefore n t)) atTop))) ∧
    Continuous fun t => limsup (fun n => x (dyadicBefore n t)) atTop := by
  have floor_lt : ∀ (n T : ℕ) (t : ℝ≥0), t < T → T ≤ n → ⌊t * 2 ^ n⌋₊ < n * 2 ^ n := by
    intro n T t ht hT
    rw [Nat.floor_lt (by positivity)]
    push_cast
    have : t < (n : ℝ≥0) := ht.trans_le (by exact_mod_cast hT)
    gcongr
  have step : ∀ (T : ℕ) (t : ℝ≥0), t < T → ∀ n ≥ max n₀ T,
      dist (x (dyadicBefore n t)) (x (dyadicBefore (n + 1) t)) ≤ (9 / 10 : ℝ) * (9 / 10) ^ n := by
    intro T t ht n hn
    have hn0 : n₀ ≤ n + 1 := (le_max_left _ _).trans (hn.le.trans (Nat.le_succ n))
    have hT : T ≤ n := (le_max_right n₀ T).trans hn
    set q := ⌊t * 2 ^ n⌋₊ with hq
    have h1 : (q : ℝ≥0) ≤ t * 2 ^ n := Nat.floor_le (by positivity)
    have h2 : t * 2 ^ n < q + 1 := Nat.lt_floor_add_one _
    have h3 : ⌊t * 2 ^ (n + 1)⌋₊ = 2 * q ∨ ⌊t * 2 ^ (n + 1)⌋₊ = 2 * q + 1 := by
      have h4 : 2 * q ≤ ⌊t * 2 ^ (n + 1)⌋₊ := by
        rw [Nat.le_floor_iff (by positivity)]
        push_cast
        calc (2 : ℝ≥0) * q ≤ 2 * (t * 2 ^ n) := by gcongr
          _ = t * 2 ^ (n + 1) := by ring
      have h5 : ⌊t * 2 ^ (n + 1)⌋₊ < 2 * q + 2 := by
        rw [Nat.floor_lt (by positivity)]
        push_cast
        calc t * 2 ^ (n + 1) = 2 * (t * 2 ^ n) := by ring
          _ < 2 * (q + 1) := by gcongr
          _ = 2 * q + 2 := by ring
      omega
    have e1 : dyadicBefore n t = ((2 * q : ℕ) : ℝ≥0) / 2 ^ (n + 1) := by
      simp only [dyadicBefore, ← hq]
      push_cast
      rw [pow_succ]
      field_simp
    have hlt := floor_lt n T t ht hT
    rcases h3 with h3 | h3
    · have : dyadicBefore (n + 1) t = dyadicBefore n t := by
        rw [e1]; simp only [dyadicBefore, h3]
      rw [this, dist_self]
      positivity
    · have e2 : dyadicBefore (n + 1) t = (((2 * q : ℕ) : ℝ≥0) + 1) / 2 ^ (n + 1) := by
        simp only [dyadicBefore, h3]
        push_cast
        rfl
      rw [e1, e2, dist_comm, Real.dist_eq]
      refine (H (n + 1) hn0 (2 * q) ?_).trans (by rw [pow_succ]; linarith)
      calc 2 * q < 2 * (n * 2 ^ n) := by omega
        _ ≤ (n + 1) * 2 ^ (n + 1) := by rw [pow_succ]; nlinarith [Nat.two_pow_pos n]
  have conv : ∀ (T : ℕ) (t : ℝ≥0), t < T →
      Tendsto (fun n => x (dyadicBefore n t)) atTop
        (𝓝 (limsup (fun n => x (dyadicBefore n t)) atTop)) ∧
      ∀ n ≥ max n₀ T, dist (x (dyadicBefore n t))
        (limsup (fun n => x (dyadicBefore n t)) atTop) ≤ 9 * (9 / 10 : ℝ) ^ n := by
    intro T t ht
    set N := max n₀ T
    have hs : ∀ m, dist (x (dyadicBefore (m + N) t)) (x (dyadicBefore (m + 1 + N) t)) ≤
        (9 / 10 : ℝ) ^ (N + 1) * (9 / 10) ^ m := by
      intro m
      have := step T t ht (m + N) (by omega)
      rw [show m + 1 + N = m + N + 1 by ring]
      refine this.trans (le_of_eq ?_)
      ring
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (9 / 10 : ℝ) _ (by norm_num) hs)
    have hy' : Tendsto (fun n => x (dyadicBefore n t)) atTop (𝓝 y) :=
      (tendsto_add_atTop_iff_nat N).1 hy
    rw [hy'.limsup_eq]
    refine ⟨hy', fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
    have := dist_le_of_le_geometric_of_tendsto (9 / 10 : ℝ) _ (by norm_num) hs hy m
    refine this.trans (le_of_eq ?_)
    rw [pow_add, pow_succ]
    ring
  have ex : ∀ t : ℝ≥0, ∃ T : ℕ, t < T := fun t => exists_nat_gt t
  refine ⟨fun t => (ex t).elim fun T hT => (conv T t hT).1, ?_⟩
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨T, hT⟩ := ex (t + 1)
  have hgeo : Tendsto (fun n : ℕ => 19 * (9 / 10 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 19
  obtain ⟨n, hn1, hn2⟩ := ((hgeo.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop (max n₀ T))).exists
  refine ⟨(1 / 2) ^ n, by positivity, fun s hs => ?_⟩
  have hsT : s < T := by
    refine lt_of_lt_of_le ?_ hT.le
    have h1 : dist s t < 1 := hs.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
    rw [NNReal.dist_eq] at h1
    have := (abs_lt.1 h1).2
    exact_mod_cast (by linarith : (s : ℝ) < t + 1)
  have htT : t < T := lt_of_le_of_lt (by simp) hT
  have near : ∀ a b : ℝ≥0, a ≤ b → b < T → dist b a < (1 / 2 : ℝ) ^ n →
      dist (x (dyadicBefore n a)) (x (dyadicBefore n b)) ≤ (9 / 10 : ℝ) ^ n := by
    intro a b hab hb hd
    have h1 : ⌊a * 2 ^ n⌋₊ ≤ ⌊b * 2 ^ n⌋₊ := Nat.floor_mono (by gcongr)
    have h2 : b * 2 ^ n < a * 2 ^ n + 1 := by
      rw [NNReal.dist_eq] at hd
      have h3 := (abs_lt.1 hd).2
      have h4 : (b : ℝ) * 2 ^ n < a * 2 ^ n + 1 := by
        have h5 : (0 : ℝ) < 2 ^ n := by positivity
        have h6 : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
        nlinarith
      exact_mod_cast h4
    have h3 : ⌊b * 2 ^ n⌋₊ ≤ ⌊a * 2 ^ n⌋₊ + 1 := by
      rw [← Nat.floor_add_one (by positivity)]
      exact Nat.floor_mono h2.le
    rcases (by omega : ⌊b * 2 ^ n⌋₊ = ⌊a * 2 ^ n⌋₊ ∨ ⌊b * 2 ^ n⌋₊ = ⌊a * 2 ^ n⌋₊ + 1) with h4 | h4
    · simp only [dyadicBefore, h4, dist_self]
      positivity
    · rw [dist_comm, Real.dist_eq]
      have := H n ((le_max_left _ _).trans hn2) ⌊a * 2 ^ n⌋₊
        (floor_lt n T a (hab.trans_lt hb) ((le_max_right _ _).trans hn2))
      simp only [dyadicBefore, h4]
      push_cast
      exact this
  have hst : dist (x (dyadicBefore n s)) (x (dyadicBefore n t)) ≤ (9 / 10 : ℝ) ^ n := by
    rcases le_total s t with h | h
    · exact near s t h htT (by rwa [dist_comm])
    · rw [dist_comm]; exact near t s h hsT hs
  have h1 := (conv T s hsT).2 n hn2
  have h2 := (conv T t htT).2 n hn2
  calc _ ≤ _ := dist_triangle4 _ (x (dyadicBefore n s)) (x (dyadicBefore n t)) _
    _ ≤ 9 * (9 / 10 : ℝ) ^ n + (9 / 10 : ℝ) ^ n + 9 * (9 / 10 : ℝ) ^ n := by
        rw [dist_comm] at h1
        gcongr
    _ = 19 * (9 / 10 : ℝ) ^ n := by ring
    _ < ε := hn1

end ConditionalDriftTestPower
