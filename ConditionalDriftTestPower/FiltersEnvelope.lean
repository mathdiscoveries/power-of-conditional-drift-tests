/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersNP
public import ConditionalDriftTestPower.FiltersLimit

/-!
# The power of a feasible test is at most the pointwise optimum
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {ρ : ℝ}

/-- The part `(ρ τ - c)₊` of the price drift that exceeds the bound. -/
noncomputable def residual (ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) (τ : ℝ≥0)
    (j : Channel lam) : ℝ := max (ρ * τ - driftBound ζ lam j.1) 0

theorem residual_nonneg (ζ : ℝ) (ρ : ℝ) (τ : ℝ≥0) (j : Channel lam) :
    0 ≤ residual ζ lam ρ τ j := le_max_right _ _

theorem abs_residual_le (ζ : ℝ) (ρ : ℝ) (τ : ℝ≥0) (j : Channel lam) :
    |residual ζ lam ρ τ j| ≤ |ρ * τ| + |ζ| := by
  rw [abs_of_nonneg (residual_nonneg ζ ρ τ j)]
  refine max_le ?_ (by positivity)
  have h1 := abs_le.1 (abs_driftBound_le ζ lam j.1)
  linarith [le_abs_self (ρ * τ)]

theorem memLp_residual (ζ : ℝ) (ρ : ℝ) (τ : ℝ≥0) :
    MemLp (fun z : Channel lam × ℝ => residual ζ lam ρ τ z.1) 2 (clockMeasure lam) :=
  memLp_channel (abs_residual_le ζ ρ τ)

theorem driftShift_nonneg (ζ : ℝ) (ρ : ℝ) (τ : ℝ≥0) : 0 ≤ driftShift ζ lam ρ τ :=
  Real.sqrt_nonneg _

theorem driftShift_sq (ζ : ℝ) (ρ : ℝ) (τ : ℝ≥0) :
    driftShift ζ lam ρ τ ^ 2 = ∫ z, residual ζ lam ρ τ z.1 ^ 2 ∂clockMeasure lam :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- The field that integrates the residual against the price paths. -/
noncomputable def residualField (ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) (τ : ℝ≥0) :
    Score × Channel lam × ℝ → ℝ := pairField (fun z => residual ζ lam ρ τ z.1) fun _ => 0

/-- The null field closest to the alternative: `min(c, ρ τ)` and `σ τ`. -/
noncomputable def nullField (ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) (τ : ℝ≥0) :
    Score × Channel lam × ℝ → ℝ :=
  pairField (fun z => min (driftBound ζ lam z.1.1) (ρ * τ)) fun _ => √(1 - ρ ^ 2) * τ

theorem altField_eq (ζ : ℝ) (ρ : ℝ) (τ : ℝ≥0) (z : Score × Channel lam × ℝ) :
    altField lam ρ τ z = nullField ζ lam ρ τ z + residualField ζ lam ρ τ z := by
  obtain ⟨a, z⟩ := z
  cases a
  · show τ * ρ = min (driftBound ζ lam z.1.1) (ρ * τ) +
      max (ρ * τ - driftBound ζ lam z.1.1) 0
    rcases le_total (driftBound ζ lam z.1.1) (ρ * τ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  · show τ * √(1 - ρ ^ 2) = √(1 - ρ ^ 2) * τ + 0
    ring

theorem memLp_residualField (ζ : ℝ) (ρ : ℝ) (τ : ℝ≥0) :
    MemLp (residualField ζ lam ρ τ) 2 (chanMeasure lam) :=
  memLp_pairField (memLp_residual ζ ρ τ) MemLp.zero'

theorem integral_residualField_sq (ζ : ℝ) (ρ : ℝ) (τ : ℝ≥0) :
    ∫ z, residualField ζ lam ρ τ z ^ 2 ∂chanMeasure lam = driftShift ζ lam ρ τ ^ 2 := by
  rw [residualField, integral_price_sq (memLp_residual ζ ρ τ), driftShift_sq]

/-- Every feasible test satisfies the size constraint at the closest null field. -/
theorem size_nullField (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {α ζ : ℝ} (hζ : 0 ≤ ζ)
    (τ : ℝ≥0) {f : S.Ω → ℝ} (hf : S.IsFeasible α ζ lam f) :
    MemLp (nullField ζ lam ρ τ) 2 (chanMeasure lam) ∧
      ∫ ω, f ω * expDensity S lam (nullField ζ lam ρ τ) ω ∂S.P ≤ α := by
  have hρτ : 0 ≤ ρ * τ := mul_nonneg hρ.1 τ.coe_nonneg
  let a : Channel lam → ℝ := fun j => min (driftBound ζ lam j.1) (ρ * τ)
  let d : Channel lam → ℝ := fun _ => √(1 - ρ ^ 2) * τ
  have h0 : ∀ j, 0 ≤ a j := fun j => le_min (driftBound_nonneg hζ lam j.1) hρτ
  have ha : ∀ j, |a j| ≤ ρ * τ + |√(1 - ρ ^ 2) * τ| := fun j => by
    rw [abs_of_nonneg (h0 j)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hd : ∀ j, |d j| ≤ ρ * τ + |√(1 - ρ ^ 2) * τ| := fun j => le_add_of_nonneg_left hρτ
  have hb : ∀ j : Channel lam, |a j| ≤ driftBound ζ lam j.1 := fun j => by
    rw [abs_of_nonneg (h0 j)]
    exact min_le_left _ _
  exact ⟨memLp_pairField (memLp_channel ha) (memLp_channel hd),
    feasible_channel_le (a := a) (d := d) hf ha hd hb⟩

/-- Let `λ ∈ [0, ∞]`, `0 < α < 1`, `ζ ≥ 0`, `0 ≤ ρ ≤ 1` and `τ ≥
0`. The power at `τ` of a feasible test is at most `Φ(Φ⁻¹(α) + ‖(ρ τ - c)₊‖)`. If the shift is
positive and this value is attained, the test equals almost surely the indicator of large values of
the integral of `(ρ τ - c)₊`. -/
theorem feasible_power_le (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {α ζ : ℝ} (hα : 0 < α ∧ α < 1) (hζ : 0 ≤ ζ)
    (τ : ℝ≥0) {f : S.Ω → ℝ} (hf : S.IsFeasible α ζ lam f) :
    ∫ ω, f ω * S.altDensity lam ρ τ ω ∂S.P ≤ envelope α ζ lam ρ τ ∧
      (0 < driftShift ζ lam ρ τ →
        ∫ ω, f ω * S.altDensity lam ρ τ ω ∂S.P = envelope α ζ lam ρ τ →
        ∃ t : ℝ, f =ᵐ[S.P] {ω | t < wint S lam (residualField ζ lam ρ τ) ω}.indicator
          fun _ => 1) := by
  obtain ⟨hn, hsize⟩ := size_nullField hρ hζ τ hf
  have hfm : AEStronglyMeasurable f S.P :=
    (hf.1.mono (pathSigma_le S lam) le_rfl).aestronglyMeasurable
  have e : ∫ ω, f ω * S.altDensity lam ρ τ ω ∂S.P =
      ∫ ω, f ω * expDensity S lam (altField lam ρ τ) ω ∂S.P := by
    refine integral_congr_ae ?_
    filter_upwards [altDensity_ae_expDensity (S := S) hρ τ] with ω h
    rw [h]
  rw [e, envelope]
  rcases (driftShift_nonneg (lam := lam) ζ ρ τ).eq_or_lt with h0 | h0
  · refine ⟨?_, fun h => absurd h0 h.ne⟩
    have h1 := integral_residualField_sq (lam := lam) ζ ρ τ
    rw [← h0, zero_pow two_ne_zero, integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (memLp_residualField ζ ρ τ).integrable_sq] at h1
    have h2 : altField lam ρ τ =ᵐ[chanMeasure lam] nullField ζ lam ρ τ := by
      filter_upwards [h1] with z hz
      rw [altField_eq ζ, pow_eq_zero_iff two_ne_zero |>.1 hz, add_zero]
    have h3 : expDensity S lam (altField lam ρ τ) = expDensity S lam (nullField ζ lam ρ τ) := by
      ext ω
      rw [expDensity, expDensity, wint_congr h2]
      congr 3
      exact integral_congr_ae (h2.mono fun z hz => by simp only [hz])
    rw [h3, ← h0, add_zero, normalCDF_normalQuantile hα.1 hα.2]
    exact hsize
  · have h1 := neyman_pearson (S := S) (altField_eq ζ ρ τ) hn (memLp_residualField ζ ρ τ) h0
      (integral_residualField_sq ζ ρ τ) hα hfm hf.2.1 hsize
    exact ⟨h1.1, fun _ h => ⟨_, h1.2 h⟩⟩

/-- When the shift is positive, the normalized residual is a unit filter with the optimal power. -/
theorem residual_filter (ζ : ℝ) (ρ : ℝ) {α : ℝ} (τ : ℝ≥0)
    (h0 : 0 < driftShift ζ lam ρ τ) :
    IsUnitFilter lam (fun z => (driftShift ζ lam ρ τ)⁻¹ * residual ζ lam ρ τ z.1) ∧
      filterCurve ζ lam ρ α (fun z => (driftShift ζ lam ρ τ)⁻¹ * residual ζ lam ρ τ z.1) τ =
        envelope α ζ lam ρ τ := by
  have hs := driftShift_sq (lam := lam) ζ ρ τ
  refine ⟨⟨(memLp_residual ζ ρ τ).const_mul _, ?_⟩, ?_⟩
  · simp only [mul_pow]
    rw [integral_const_mul, ← hs]
    field_simp
  · rw [filterCurve, envelope]
    congr 2
    have e : ∀ z : Channel lam × ℝ, ρ * τ * ((driftShift ζ lam ρ τ)⁻¹ * residual ζ lam ρ τ z.1) -
        driftBound ζ lam z.1.1 * |(driftShift ζ lam ρ τ)⁻¹ * residual ζ lam ρ τ z.1| =
        (driftShift ζ lam ρ τ)⁻¹ * residual ζ lam ρ τ z.1 ^ 2 := by
      intro z
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 h0.le) (residual_nonneg _ _ _ _))]
      have : (ρ * τ - driftBound ζ lam z.1.1) * residual ζ lam ρ τ z.1 =
          residual ζ lam ρ τ z.1 ^ 2 := by
        rw [residual]
        rcases le_total (ρ * τ - driftBound ζ lam z.1.1) 0 with h | h
        · rw [max_eq_right h]; ring
        · rw [max_eq_left h]; ring
      rw [← this]
      ring
    simp only [e]
    rw [integral_const_mul, ← hs]
    field_simp

/-- The pointwise optimum is a continuous function of the strength. -/
theorem envelope_continuous (α ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) :
    Continuous (envelope α ζ lam ρ) := by
  unfold envelope
  refine normalCDF_continuous.comp (continuous_const.add ?_)
  unfold driftShift
  refine Real.continuous_sqrt.comp (continuous_iff_continuousAt.2 fun τ₀ => ?_)
  refine continuousAt_of_dominated (bound := fun _ => (|ρ| * (τ₀ + 1) + |ζ|) ^ 2) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun τ => (memLp_residual ζ ρ τ).aestronglyMeasurable.pow 2
  · filter_upwards [Iio_mem_nhds (lt_add_one τ₀)] with τ hτ
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_residual_le ζ ρ τ z.1).trans ?_) 2
    have h1 : (τ : ℝ) ≤ τ₀ + 1 := by exact_mod_cast (le_of_lt hτ : τ ≤ τ₀ + 1)
    rw [abs_mul, abs_of_nonneg τ.coe_nonneg]
    gcongr
  · refine ae_of_all _ fun z => Continuous.continuousAt ?_
    fun_prop

end ConditionalDriftTestPower.Filters
