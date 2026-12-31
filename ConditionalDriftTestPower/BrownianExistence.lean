/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.BrownianModification
public import ConditionalDriftTestPower.Defs
public import ConditionalDriftTestPower.PreBrownianExistence

/-!
# Existence of independent Brownian motions

Countably many independent copies of a Brownian motion with almost surely continuous paths live on
an infinite product space.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- A probability space with the required independent Brownian motions exists. -/
theorem gaussianPaths_exist : Nonempty GaussianPaths.{0} := by
  obtain ⟨Ω, mΩ, P, hP, X, hXm, hX⟩ := exists_preBrownian
  obtain ⟨B, hBm, hB⟩ := exists_brownian_modification hX hXm
  let Q : Measure (Score × ℕ → Ω) := Measure.infinitePi fun _ => P
  have mp : ∀ z : Score × ℕ, MeasurePreserving (fun ω : Score × ℕ → Ω => ω z) Q P := fun z =>
    measurePreserving_eval_infinitePi (fun _ : Score × ℕ => P) z
  refine ⟨⟨Score × ℕ → Ω, inferInstance, Q, inferInstance, fun z t ω => B t (ω z), ?_, ?_, ?_⟩⟩
  · exact fun z t => (hBm t).comp (measurable_pi_apply z)
  · refine fun z => ⟨⟨fun I => ?_⟩, ?_⟩
    · exact (hB.hasLaw I).comp (mp z).hasLaw
    · exact (mp z).quasiMeasurePreserving.ae hB.cont
  · exact iIndepFun_infinitePi (P := fun _ : Score × ℕ => P) (X := fun _ ω t => B t ω)
      fun _ => measurable_pi_iff.2 hBm

end ConditionalDriftTestPower
