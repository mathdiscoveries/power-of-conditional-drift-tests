/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Wiener

/-!
# The cost, the integral and the branching test of deterministic filters
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

/-- The cost `∫ c |g| dA` of a deterministic filter. -/
noncomputable def filterCost (ζ : ℝ) (lam : ℝ≥0∞) (g : Channel lam × ℝ → ℝ) : ℝ :=
  ∫ z, driftBound ζ lam z.1.1 * |g z| ∂clockMeasure lam

/-- The integral of a deterministic filter against the price paths. -/
noncomputable def filterInt (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (g : Channel lam × ℝ → ℝ) :
    Lp ℝ 2 S.P := wint S lam (pairField g fun _ => 0)

open Classical in
/-- The test that follows `g` on the event `E` and `g'` otherwise. -/
noncomputable def branchTest (S : GaussianPaths.{u}) (ζ : ℝ) (lam : ℝ≥0∞) (b : ℝ) (E : Set S.Ω)
    (g g' : Channel lam × ℝ → ℝ) (ω : S.Ω) : ℝ :=
  if (ω ∈ E ∧ normalQuantile (1 - b) < filterInt S lam g ω - filterCost ζ lam g) ∨
      (ω ∉ E ∧ normalQuantile (1 - b) < filterInt S lam g' ω - filterCost ζ lam g') then 1 else 0

end ConditionalDriftTestPower
