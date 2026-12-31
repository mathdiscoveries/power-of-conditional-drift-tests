/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The clocks at the two extreme densities

For `λ = 0` and `λ = ∞` there is one channel, its clock is `A_1(x) = x²`, and `dA` is a probability
measure.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The measure `dA` on channel and time. -/
noncomputable def clockMeasure (lam : ℝ≥0∞) : Measure (Channel lam × ℝ) :=
  Measure.sum fun j : Channel lam =>
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      fun x => ENNReal.ofReal (clockDensity lam j x)).map (Prod.mk j)

variable {lam : ℝ≥0∞}

theorem clockDensity_endpoint (h : lam = 0 ∨ lam = ⊤) (j : ℕ) (x : ℝ) :
    clockDensity lam j x = 2 * x := ite_eq_left h

theorem clock_endpoint (h : lam = 0 ∨ lam = ⊤) (j : ℕ) (x : ℝ) :
    (clock lam j x : ℝ) = x ^ 2 := by
  have : ∫ y in (0 : ℝ)..x, clockDensity lam j y = x ^ 2 := by
    simp only [clockDensity_endpoint h]
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [clock, this, Real.coe_toNNReal _ (sq_nonneg x)]

/-- The only channel at an extreme density. -/
theorem channel_endpoint (h : lam = 0 ∨ lam = ⊤) (j : Channel lam) :
    j = ⟨1, le_rfl, fun _ => rfl⟩ := Subtype.ext (j.2.2 h)

theorem clockMeasure_endpoint (h : lam = 0 ∨ lam = ⊤) :
    clockMeasure lam = ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      fun x => ENNReal.ofReal (2 * x)).map (Prod.mk ⟨1, le_rfl, fun _ => rfl⟩) := by
  let _ : Unique (Channel lam) := ⟨⟨⟨1, le_rfl, fun _ => rfl⟩⟩, channel_endpoint h⟩
  rw [clockMeasure]
  simp only [clockDensity_endpoint h]
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_fintype, Fintype.sum_unique]
  rfl

theorem isProbabilityMeasure_clockMeasure_endpoint (h : lam = 0 ∨ lam = ⊤) :
    IsProbabilityMeasure (clockMeasure lam) := by
  constructor
  rw [clockMeasure_endpoint h, Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  · exact (Continuous.integrableOn_Icc (by fun_prop))
  · refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_)
    exact mul_nonneg zero_le_two hx.1

/-- A function of the channel alone integrates to its value at the only channel. -/
theorem integral_channel_endpoint (h : lam = 0 ∨ lam = ⊤) (F : Channel lam × ℝ → ℝ) (c : ℝ)
    (hF : ∀ j x, F (j, x) = c) : ∫ z, F z ∂clockMeasure lam = c := by
  have := isProbabilityMeasure_clockMeasure_endpoint h
  rw [show F = fun _ => c from funext fun z => hF z.1 z.2]
  simp

end ConditionalDriftTestPower
