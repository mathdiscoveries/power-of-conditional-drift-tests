/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Crash
public import ConditionalDriftTestPower.NoPower
public import ConditionalDriftTestPower.SharpLimit

/-!
# The main theorem

The three parts are proved in `Crash.lean` (the bound for one design), `NoPower.lean` (allowed
magnitudes above the scale `√(v_N min(n, h))`) and `SharpLimit.lean` (allowed magnitudes below it).
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- **The main theorem.** Fix `0 < α < 1` and `ζ > 0`.

(A) For every design, every `0 ≤ τ ≤ √h`, every allowed magnitude `r` and every test `φ` whose
expectation is at most `α` under every martingale law, the power of `φ` at `τ` is at most
`α + E min(1, ∑_t p_t(r))`, with the expectation taken under the alternative at `τ`. If the allowed
magnitudes are unbounded, then `β(τ) = α` for every `0 ≤ τ ≤ √h`.

(B) Along every sequence of designs with `m, n, h → ∞` and `n / 2^m → λ ∈ [0, ∞]`, if
`M_N / √(v_N min(n, h)) → ∞`, then `sup_{0 ≤ τ ≤ T} |β_N(τ) - α| → 0` for every finite `T ≥ 0`.

(C) Along every such sequence, if `M_N / √(v_N min(n, h)) → 0`, `ρ_N → ρ ∈ (0, 1)` and the
normalized squared magnitudes have negligible tails, then the closed sets of record power curves
converge in Hausdorff distance to the closed set of Gaussian power curves, and
`β_N(τ) → Φ(Φ⁻¹(α) + s_λ(τ))` for every fixed `τ ≥ 0`. -/
theorem marked_word_power.{u} (S : GaussianPaths.{u}) {α ζ : ℝ} (hα : 0 < α ∧ α < 1) (hζ : 0 < ζ) :
    ((∀ (d : WordDesign) (τ : ℝ≥0), (τ : ℝ) ≤ √d.h → ∀ r ∈ d.radii,
        ∀ φ : Record d.radii d.m d.n → ℝ, IsTest φ →
          (∀ Q : Measure (Record d.radii d.m d.n), IsMartingaleLaw Q → ∫ ω, φ ω ∂Q ≤ α) →
          power d.law φ τ ≤ α + ∫ ω, min 1 (∑ t : Fin d.n, crashFraction d.law τ r t ω)
            ∂alternativeLaw d.m d.n d.law τ) ∧
      ∀ d : WordDesign, supRadius d.radii = ⊤ → ∀ τ : ℝ≥0, (τ : ℝ) ≤ √d.h → d.beta α ζ τ = α) ∧
    (∀ (d : ℕ → WordDesign) (lam : ℝ≥0∞), IsRegime d lam →
      Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 ⊤) →
      ∀ T : ℝ≥0, Tendsto (fun N => ⨆ τ : Set.Icc (0 : ℝ≥0) T, |(d N).beta α ζ τ - α|) atTop
        (𝓝 0)) ∧
    ∀ (d : ℕ → WordDesign) (lam : ℝ≥0∞) (ρ : ℝ), IsRegime d lam →
      Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 0) →
      0 < ρ → ρ < 1 → Tendsto (fun N => rho (d N).law) atTop (𝓝 ρ) → HasNegligibleTails d →
      Tendsto (fun N => curveHausdorff (closure ((d N).curves α ζ)) (closure (S.region α ζ lam ρ)))
          atTop (𝓝 0) ∧
        ∀ τ : ℝ≥0, Tendsto (fun N => (d N).beta α ζ τ) atTop
          (𝓝 (normalCDF (normalQuantile α + limitShift ζ lam ρ τ))) :=
  ⟨⟨fun d _ _ _ hr _ hφ h => power_le_crashFraction d _ hr hφ h,
      fun d hR τ _ => beta_eq_of_unbounded d hα.1.le hα.2.le hζ.le hR τ⟩,
    fun _ _ h hM T => no_power_beyond S hα hζ h hM T,
    fun _ _ _ h hM h0 h1 hρ ht => sharp_limit S hα hζ h hM h0 h1 hρ ht⟩

end ConditionalDriftTestPower
