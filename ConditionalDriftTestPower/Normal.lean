/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Defs
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The standard normal distribution function and its quantile

`Φ` is continuous and strictly increasing with values in `(0, 1)`, and the quantile is its inverse.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

theorem normalCDF_eq (x : ℝ) : normalCDF x = (gaussianReal 0 1).real (Set.Iic x) := by
  rw [normalCDF, cdf_eq_real]

theorem gaussian_singleton (x : ℝ) : gaussianReal 0 1 {x} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_singleton x

theorem gaussian_Ioc_pos {x y : ℝ} (h : x < y) : 0 < (gaussianReal 0 1).real (Set.Ioc x y) := by
  rw [measureReal_def]
  refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
  have := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)) h0
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
  linarith

theorem normalCDF_sub {x y : ℝ} (h : x ≤ y) :
    normalCDF y = normalCDF x + (gaussianReal 0 1).real (Set.Ioc x y) := by
  rw [normalCDF_eq, normalCDF_eq, ← Set.Iic_union_Ioc_eq_Iic h,
    measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]

theorem normalCDF_strictMono : StrictMono normalCDF := fun x y h => by
  rw [normalCDF_sub h.le]
  linarith [gaussian_Ioc_pos h]

theorem normalCDF_tendsto_atTop : Tendsto normalCDF atTop (𝓝 1) := tendsto_cdf_atTop _

theorem normalCDF_tendsto_atBot : Tendsto normalCDF atBot (𝓝 0) := tendsto_cdf_atBot _

theorem normalCDF_pos (x : ℝ) : 0 < normalCDF x :=
  (cdf_nonneg _ (x - 1)).trans_lt (normalCDF_strictMono (by linarith : x - 1 < x))

theorem normalCDF_lt_one (x : ℝ) : normalCDF x < 1 :=
  (normalCDF_strictMono (by linarith : x < x + 1)).trans_le (cdf_le_one _ (x + 1))

theorem normalCDF_continuous : Continuous normalCDF := by
  rw [continuous_iff_continuousAt]
  intro x
  refine continuousAt_iff_continuous_left_right.2 ⟨?_, (cdf (gaussianReal 0 1)).right_continuous x⟩
  have h1 := (cdf (gaussianReal 0 1)).mono.tendsto_leftLim x
  have h2 : Function.leftLim (cdf (gaussianReal 0 1)) x = cdf (gaussianReal 0 1) x := by
    have h3 := (cdf (gaussianReal 0 1)).measure_singleton x
    rw [measure_cdf, gaussian_singleton] at h3
    have h4 := ENNReal.ofReal_eq_zero.1 h3.symm
    exact le_antisymm ((cdf (gaussianReal 0 1)).mono.leftLim_le le_rfl) (by linarith)
  rw [← continuousWithinAt_Iio_iff_Iic]
  show Tendsto normalCDF (𝓝[<] x) (𝓝 (normalCDF x))
  rw [show normalCDF x = Function.leftLim (cdf (gaussianReal 0 1)) x from h2.symm]
  exact h1

/-- The quantile inverts `Φ`. -/
theorem normalQuantile_normalCDF (x : ℝ) : normalQuantile (normalCDF x) = x := by
  have : {y : ℝ | normalCDF x ≤ normalCDF y} = Set.Ici x := by
    ext y
    exact normalCDF_strictMono.le_iff_le
  rw [normalQuantile, this, csInf_Ici]

/-- `Φ` inverts the quantile on `(0, 1)`. -/
theorem normalCDF_normalQuantile {b : ℝ} (h0 : 0 < b) (h1 : b < 1) :
    normalCDF (normalQuantile b) = b := by
  obtain ⟨x, hx⟩ : b ∈ Set.range normalCDF := by
    refine mem_range_of_exists_le_of_exists_ge normalCDF_continuous ?_ ?_
    · obtain ⟨x, hx⟩ := (normalCDF_tendsto_atBot.eventually (gt_mem_nhds h0)).exists
      exact ⟨x, hx.le⟩
    · obtain ⟨x, hx⟩ := (normalCDF_tendsto_atTop.eventually (lt_mem_nhds h1)).exists
      exact ⟨x, hx.le⟩
  rw [← hx, normalQuantile_normalCDF]

end ConditionalDriftTestPower
