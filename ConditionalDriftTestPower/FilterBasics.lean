/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.GaussianBasics

/-!
# Deterministic filters

A deterministic filter is a real function of channel and time in `L²(dA)` with norm one. Its
one-sided test compares `∫ g dB - ∫ c |g| dA` with a normal quantile. The definitions below are used
to find the largest power of a feasible Gaussian test at one strength.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The value of a simple field in channel `z.1` at time `z.2`. -/
noncomputable def SimpleField.value.{u} {S : GaussianPaths.{u}} {lam : ℝ≥0∞}
    (u : SimpleField S lam) (ω : S.Ω) (z : Channel lam × ℝ) : ℝ :=
  ∑ i : Fin u.size, ∑ j ∈ u.supp,
    Set.indicator ({j} ×ˢ Set.Ioc (u.time i.castSucc) (u.time i.succ)) (fun _ => u.coeff i j ω) z

/-- The norm `‖(ρ τ - c)_+‖` in `L²(dA)`. -/
noncomputable def driftShift (ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) (τ : ℝ≥0) : ℝ :=
  √(∫ z, max (ρ * τ - driftBound ζ lam z.1.1) 0 ^ 2 ∂clockMeasure lam)

/-- The pointwise optimum `Φ(Φ⁻¹(α) + ‖(ρ τ - c)_+‖)`. -/
noncomputable def envelope (α ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) (τ : ℝ≥0) : ℝ :=
  normalCDF (normalQuantile α + driftShift ζ lam ρ τ)

/-- A deterministic filter: a real function of channel and time in `L²(dA)` with norm one. -/
def IsUnitFilter (lam : ℝ≥0∞) (g : Channel lam × ℝ → ℝ) : Prop :=
  MemLp g 2 (clockMeasure lam) ∧ ∫ z, g z ^ 2 ∂clockMeasure lam = 1

/-- `I` is the integral `∫ g dB` of the deterministic function `g`: it is measurable in the paths
and it is the mean-square limit of `∫ u_k dB` for some deterministic simple fields `u_k` that tend
to `g` in `L²(dA)`. -/
def GaussianPaths.IsFilterIntegral.{u} (S : GaussianPaths.{u}) (lam : ℝ≥0∞)
    (g : Channel lam × ℝ → ℝ) (I : S.Ω → ℝ) : Prop :=
  Measurable[S.pathSigma lam] I ∧ ∃ u : ℕ → SimpleField S lam,
    (∀ k i j ω ω', (u k).coeff i j ω = (u k).coeff i j ω') ∧
    (∀ ω, Tendsto (fun k => eLpNorm (fun z => (u k).value ω z - g z) 2 (clockMeasure lam)) atTop
      (𝓝 0)) ∧
    Tendsto (fun k => eLpNorm (fun ω => (u k).integral .price ω - I ω) 2 S.P) atTop (𝓝 0)

/-- The rejection region `∫ g dB - ∫ c |g| dA > Φ⁻¹(1 - b)` of the filter `g` at level `b`, where
`I` stands for `∫ g dB`. -/
def GaussianPaths.filterReject.{u} (S : GaussianPaths.{u}) (ζ : ℝ) (lam : ℝ≥0∞) (b : ℝ)
    (g : Channel lam × ℝ → ℝ) (I : S.Ω → ℝ) : Set S.Ω :=
  {ω | normalQuantile (1 - b) < I ω - ∫ z, driftBound ζ lam z.1.1 * |g z| ∂clockMeasure lam}

/-- The power curve `Φ(Φ⁻¹(b) + ∫ (ρ τ g - c |g|) dA)` of a deterministic filter of level `b`. -/
noncomputable def filterCurve (ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) (b : ℝ) (g : Channel lam × ℝ → ℝ)
    (τ : ℝ≥0) : ℝ :=
  normalCDF (normalQuantile b +
    ∫ z, (ρ * τ * g z - driftBound ζ lam z.1.1 * |g z|) ∂clockMeasure lam)

end ConditionalDriftTestPower
