/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Riemann sums of a bounded Lipschitz function
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks.Skellam

open MeasureTheory Filter Topology

/-- If `|G a - G b| ≤ K |a - b|` and `|G| ≤ C` on the line, `x ≥ 0` and `n ≥ 1`, then the left
Riemann sum of `G` with step `1 / n` and `⌊n x⌋` terms is within `(K x + C) / n` of
`∫_0^x G`. -/
theorem abs_riemann_sub_le {G : ℝ → ℝ} {K C : ℝ} (hG : ∀ a b, |G a - G b| ≤ K * |a - b|)
    (hK : 0 ≤ K) (hC : ∀ a, |G a| ≤ C) {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    |(∑ t ∈ Finset.range ⌊(n : ℝ) * x⌋₊, G (t / n)) / n - ∫ y in (0 : ℝ)..x, G y| ≤
      (K * x + C) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont : Continuous G := (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩)
    fun a b => by
      rw [Real.dist_eq, Real.dist_eq]
      exact hG a b).continuous
  have hint : ∀ a b, IntervalIntegrable G volume a b := fun a b => hcont.intervalIntegrable a b
  set N := ⌊(n : ℝ) * x⌋₊ with hN
  have hN1 : (N : ℝ) ≤ n * x := Nat.floor_le (by positivity)
  have hN2 : (n : ℝ) * x < N + 1 := Nat.lt_floor_add_one _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := volume)
    (a := fun k : ℕ => (k : ℝ) / n) (n := N) fun k _ => hint _ _
  simp only [Nat.cast_zero, zero_div] at hsum
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (N / n)) (hint (N / n) x),
    ← hsum, Finset.sum_div, ← sub_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range N,
      |G (k / n) / n - ∫ y in (k : ℝ) / n..((k + 1 : ℕ) : ℝ) / n, G y| ≤ K / n / n := fun k _ => by
    have hstep : ((k + 1 : ℕ) : ℝ) / n - (k : ℝ) / n = 1 / n := by
      push_cast
      ring
    have hle : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n := by
      rw [← sub_nonneg, hstep]
      positivity
    have h1 : G (k / n) / n = ∫ _ in (k : ℝ) / n..((k + 1 : ℕ) : ℝ) / n, G (k / n) := by
      rw [intervalIntegral.integral_const, hstep, smul_eq_mul]
      ring
    rw [h1, ← intervalIntegral.integral_sub intervalIntegrable_const (hint _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := K / n)
      (a := (k : ℝ) / n) (b := ((k + 1 : ℕ) : ℝ) / n) (f := fun y => G (k / n) - G y)
      fun y hy => by
        rw [Set.uIoc_of_le hle] at hy
        rw [Real.norm_eq_abs]
        refine (hG _ _).trans ?_
        rw [div_eq_mul_one_div K]
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 hy.1), ← hstep]
        linarith [hy.2]
    rw [hstep, abs_of_pos (by positivity : (0 : ℝ) < 1 / n), mul_one_div, Real.norm_eq_abs] at h
    exact h
  have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have hd : (N : ℝ) / n ≤ x := by
    rw [div_le_iff₀ hn']
    linarith
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
    (a := (N : ℝ) / n) (b := x) (f := G) fun y _ => hC y
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hd)] at h2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h3 : C * (x - N / n) ≤ C / n := by
    rw [div_eq_mul_one_div C]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
    linarith
  have h4 : (N : ℝ) * (K / n / n) ≤ K * x / n := by
    calc (N : ℝ) * (K / n / n) = K * (N / n) / n := by ring
      _ ≤ K * x / n := by gcongr
  rw [add_div]
  exact (abs_sub _ _).trans (add_le_add (h1.trans h4) (h2.trans h3))

/-- Riemann sums with perturbed points. If `|G a - G b| ≤ K |a - b|` and `|G| ≤ C` on the line,
`0 ≤ x ≤ 1`, `n → ∞`, and the points `s i t` are within `δ i → 0` of `t / n` for all `t < n`,
then `n⁻¹ ∑_{t < ⌊n x⌋} G (s i t)` tends to `∫_0^x G`. -/
theorem tendsto_riemann_sum {ι : Type*} {l : Filter ι} {G : ℝ → ℝ} {K C : ℝ}
    (hG : ∀ a b, |G a - G b| ≤ K * |a - b|) (hK : 0 ≤ K) (hC : ∀ a, |G a| ≤ C) {n : ι → ℕ}
    (hn : Tendsto n l atTop) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {s : ι → ℕ → ℝ} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (hs : ∀ i, ∀ t < n i, |s i t - t / n i| ≤ δ i) :
    Tendsto (fun i => (∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊, G (s i t)) / n i) l
      (𝓝 (∫ y in (0 : ℝ)..x, G y)) := by
  have hn' : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hb : Tendsto (fun i => K * δ i + (K * x + C) / n i) l (𝓝 0) := by
    simpa using (hδ.const_mul K).add (hn'.const_div_atTop (K * x + C))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) ?_ hb
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  have hi' : (0 : ℝ) < n i := by exact_mod_cast hi
  have hN : ⌊(n i : ℝ) * x⌋₊ ≤ n i := by
    refine Nat.floor_le_of_le ?_
    nlinarith [hx.2]
  have h1 : |(∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊, G (s i t)) / n i -
      (∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊, G (t / n i)) / n i| ≤ K * δ i := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hi', div_le_iff₀ hi']
    have hδ0 : 0 ≤ δ i := (abs_nonneg _).trans (hs i 0 hi)
    calc _ ≤ ∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊, |G (s i t) - G (t / n i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range ⌊(n i : ℝ) * x⌋₊, K * δ i := by
          refine Finset.sum_le_sum fun t ht => (hG _ _).trans ?_
          exact mul_le_mul_of_nonneg_left
            (hs i t ((Finset.mem_range.1 ht).trans_le hN)) hK
      _ = ⌊(n i : ℝ) * x⌋₊ * (K * δ i) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ n i * (K * δ i) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hN
      _ = K * δ i * n i := mul_comm _ _
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 (abs_riemann_sub_le hG hK hC hi hx.1))

end ConditionalDriftTestPower.Clocks.Skellam
