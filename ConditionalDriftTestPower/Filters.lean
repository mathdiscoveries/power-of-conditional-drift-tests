/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersFormula
public import ConditionalDriftTestPower.GaussRegion

/-!
# Deterministic filters and the pointwise optimum
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {ρ : ℝ}

/-- Let `ζ ≥ 0`, `0 < b < 1` and `0 ≤ x₀ ≤ 1`. Choosing between two unit filters that agree up to
time `x₀`, by an event observed up to time `x₀`, keeps the size at most `b` for every simple null
density with `|u_j| ≤ c_j`. -/
theorem integral_branchTest_mul_nullDensity_le {ζ : ℝ} (hζ : 0 ≤ ζ) {b : ℝ} (hb : 0 < b ∧ b < 1)
    {x₀ : ℝ} (hx : x₀ ∈ Set.Icc (0 : ℝ) 1) {E : Set S.Ω}
    (hE : MeasurableSet[S.pastPaths lam x₀] E) {g g' : Channel lam × ℝ → ℝ}
    (hg : IsUnitFilter lam g) (hg' : IsUnitFilter lam g')
    (hgg : ∀ᵐ z ∂clockMeasure lam, z.2 ≤ x₀ → g z = g' z) (u w : SimpleField S lam)
    (hu : u.IsBounded ζ) :
    ∫ ω, branchTest S ζ lam b E g g' ω * nullDensity u w ω ∂S.P ≤ b := by
  exact Filters.branch_le hζ hb hx hE hg hg' hgg u w hu

/-- **Size and power of a deterministic filter.** Let `λ ∈ [0, ∞]`, `ζ ≥ 0`, `0 < b < 1`, `0 ≤ ρ ≤ 1`,
and let `g` be a real function in `L²(dA)` of norm one. The integral `∫ g dB` exists, and for every version of it that is
measurable in the observed paths the test that rejects when `∫ g dB - ∫ c |g| dA > Φ⁻¹(1 - b)` is
feasible at level `b` and has the power curve `filterCurve ζ lam ρ b g`. -/
theorem filter_size_and_power (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {ζ : ℝ} (hζ : 0 ≤ ζ)
    {b : ℝ} (hb : 0 < b ∧ b < 1) (g : Channel lam × ℝ → ℝ) (hg : IsUnitFilter lam g) :
    (∃ I : S.Ω → ℝ, S.IsFilterIntegral lam g I) ∧
      ∀ I : S.Ω → ℝ, S.IsFilterIntegral lam g I →
        S.IsFeasible b ζ lam ((S.filterReject ζ lam b g I).indicator fun _ => 1) ∧
        ∀ τ : ℝ≥0, ∫ ω, (S.filterReject ζ lam b g I).indicator (fun _ => 1) ω *
          S.altDensity lam ρ τ ω ∂S.P = filterCurve ζ lam ρ b g τ := by
  refine ⟨Filters.exists_isFilterIntegral S hg.1, fun I hI =>
    ⟨Filters.isFeasible_filterReject hζ hb hg hI, fun τ => ?_⟩⟩
  rw [← Filters.power_filter (S := S) hρ ζ hb hg τ]
  refine integral_congr_ae ?_
  filter_upwards [Filters.filterReject_ae (ζ := ζ) (b := b) hg.1 hI] with ω h
  rw [h]

/-- For `λ ∈ [0, ∞]`, `ζ ≥ 0`, `0 < b < 1` and `0 ≤ ρ ≤ 1`, the
curve of a deterministic filter of norm one and level `b` is a Gaussian power curve at level `b`. -/
theorem exists_filterCurve_mem_region (S : GaussianPaths.{u}) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {ζ : ℝ}
    (hζ : 0 ≤ ζ) {b : ℝ} (hb : 0 < b ∧ b < 1) {g : Channel lam × ℝ → ℝ}
    (hg : IsUnitFilter lam g) :
    ∃ p ∈ S.region b ζ lam ρ, ∀ τ, p τ = filterCurve ζ lam ρ b g τ := by
  obtain ⟨⟨I, hI⟩, h⟩ := filter_size_and_power (S := S) hρ hζ hb g hg
  obtain ⟨hf, hp⟩ := h I hI
  obtain ⟨p, hpm, hpe⟩ := exists_mem_region hρ hf
  exact ⟨p, hpm, fun τ => (hpe τ).trans (hp τ)⟩

/-- The constant test of level `b ∈ [0, 1]` has the constant power curve `b`. -/
theorem const_test_mem_region (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) (ζ : ℝ)
    : ∃ p ∈ S.region b ζ lam ρ, ∀ τ, p τ = b := by
  have hf : S.IsFeasible b ζ lam fun _ => b := by
    refine ⟨measurable_const, fun _ => ⟨h0, h1⟩, fun u w _ => ?_⟩
    rw [integral_const_mul, integral_nullDensity, mul_one]
  obtain ⟨p, hp, h⟩ := exists_mem_region hρ hf
  refine ⟨p, hp, fun τ => ?_⟩
  rw [h τ, integral_const_mul, integral_altDensity hρ, mul_one]

theorem region_le_envelope (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {α ζ : ℝ} (hα : 0 < α ∧ α < 1) (hζ : 0 ≤ ζ)
    {p : C(ℝ≥0, ℝ)} (hp : p ∈ S.region α ζ lam ρ) (τ : ℝ≥0) :
    p τ ≤ envelope α ζ lam ρ τ := by
  obtain ⟨f, hf, h⟩ := hp
  rw [h τ]
  exact (Filters.feasible_power_le hρ hα hζ τ hf).1

theorem exists_region_eq_envelope (S : GaussianPaths.{u}) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {α ζ : ℝ}
    (hα : 0 < α ∧ α < 1) (hζ : 0 ≤ ζ) (τ : ℝ≥0) :
    ∃ p ∈ S.region α ζ lam ρ, p τ = envelope α ζ lam ρ τ := by
  rcases (Filters.driftShift_nonneg (lam := lam) ζ ρ τ).eq_or_lt with h0 | h0
  · obtain ⟨p, hp, h⟩ := const_test_mem_region (S := S) (lam := lam) hρ hα.1.le hα.2.le ζ
    refine ⟨p, hp, ?_⟩
    rw [h τ, envelope, ← h0, add_zero, normalCDF_normalQuantile hα.1 hα.2]
  · obtain ⟨hg, he⟩ := Filters.residual_filter (lam := lam) (α := α) ζ ρ τ h0
    obtain ⟨p, hp, h⟩ := exists_filterCurve_mem_region S hρ hζ hα hg
    exact ⟨p, hp, (h τ).trans he⟩

theorem driftShift_sq_zero {ζ : ℝ} (ρ : ℝ) (τ : ℝ≥0) :
    driftShift ζ 0 ρ τ ^ 2 = max (ρ * τ - ζ) 0 ^ 2 := by
  rw [Filters.driftShift_sq]
  simp only [Filters.residual, driftBound, ite_true, integral_const, probReal_univ, one_smul]

theorem driftShift_sq_top (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {ζ : ℝ} (τ : ℝ≥0) :
    driftShift ζ ⊤ ρ τ ^ 2 = (ρ * τ) ^ 2 := by
  have h : 0 ≤ ρ * τ := mul_nonneg hρ.1 τ.coe_nonneg
  rw [Filters.driftShift_sq]
  simp only [Filters.residual, driftBound, ENNReal.top_ne_zero, ite_false, ite_true, sub_zero,
    max_eq_left h, integral_const, probReal_univ, one_smul]

theorem driftShift_sq_interior (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {ζ : ℝ} (hζ : 0 < ζ) (hlam : 0 < lam)
    (hlam' : lam < ⊤) (τ : ℝ≥0) :
    driftShift ζ lam ρ τ ^ 2 = 2 / lam.toReal * ∫ x in (0 : ℝ)..1,
      ∫ a : ℕ × ℕ, max (ρ * τ * |(a.1 : ℝ) - (a.2 : ℝ)| - ζ) 0 ^ 2
        ∂((poissonMeasure (lam.toNNReal * x.toNNReal / 2)).prod
          (poissonMeasure (lam.toNNReal * x.toNNReal / 2))) := by
  have _ := hρ
  exact Filters.driftShift_interior hζ hlam hlam' ρ τ

theorem continuous_envelope (α ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) :
    Continuous (envelope α ζ lam ρ) := by
  exact Filters.envelope_continuous α ζ lam ρ

end ConditionalDriftTestPower
