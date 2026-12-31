/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.GaussianIsometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Existence of a pre-Brownian motion

The images of the indicators of `(0, t]` under a Gaussian isometry on `L²(ℝ)` have the finite
dimensional laws of Brownian motion.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-- The indicator of `(0, t]` in `L²(ℝ)`. -/
noncomputable def initialSegment (t : ℝ≥0) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := t)) (by simp) 1

theorem inner_initialSegment (s t : ℝ≥0) :
    ⟪initialSegment s, initialSegment t⟫ = ((min s t : ℝ≥0) : ℝ) := by
  rw [initialSegment, initialSegment, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    measurableSet_Ioc measurableSet_Ioc (by simp) (by simp), Set.Ioc_inter_Ioc, measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (by positivity), NNReal.coe_min]

/-- A pre-Brownian motion with measurable coordinates exists. -/
theorem exists_preBrownian : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Ω → ℝ),
    (∀ t, Measurable (B t)) ∧ IsPreBrownianReal B P := by
  obtain ⟨Ω, mΩ, P, hP, W, hW⟩ := exists_gaussian_isometry (Lp ℝ 2 (volume : Measure ℝ))
  have hex : ∀ t : ℝ≥0, ∃ Z : Ω → ℝ, Measurable Z ∧ Z =ᵐ[P] W (initialSegment t) := fun t => by
    obtain ⟨Z, h1, h2⟩ := (Lp.aestronglyMeasurable (W (initialSegment t))).aemeasurable
    exact ⟨Z, h1, h2.symm⟩
  choose X hXm hXe using hex
  have hgp : IsGaussianProcess X P := by
    refine ⟨fun I => ?_⟩
    have hIm : Measurable fun ω => I.restrict fun t => X t ω :=
      measurable_pi_iff.2 fun i => hXm i
    refine ⟨hIm.aemeasurable, ?_⟩
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    refine ⟨0, ‖∑ i : I, L (Pi.single i 1) • initialSegment i‖₊ ^ 2, ?_⟩
    rw [Measure.map_map L.continuous.measurable hIm, ← hW]
    refine Measure.map_congr ?_
    rw [map_sum]
    have h1 : ∀ᵐ ω ∂P, ∀ i : I, X i ω = W (initialSegment i) ω :=
      ae_all_iff.2 fun i => hXe i
    have h2 : ∀ᵐ ω ∂P, ∀ i : I, W (L (Pi.single i 1) • initialSegment i) ω =
        L (Pi.single i 1) * W (initialSegment i) ω := by
      refine ae_all_iff.2 fun i => ?_
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (L (Pi.single i 1)) (W (initialSegment i))] with ω hω
      rw [hω]; rfl
    filter_upwards [h1, h2, Lp.coeFn_finsetSum Finset.univ
      (fun i : I => W (L (Pi.single i 1) • initialSegment i))] with ω a1 a2 a3
    rw [a3, Finset.sum_apply]
    simp only [a2, ← a1, Function.comp]
    have := L.toLinearMap.pi_apply_eq_sum_univ (fun i : I => X i ω)
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [mul_comm]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  have hmean : ∀ t, P[X t] = 0 := by
    intro t
    have h1 := (hgp.hasGaussianLaw_eval t).map_eq_gaussianReal
    rw [Measure.map_congr (hXe t), hW] at h1
    exact (gaussianReal_ext_iff.1 h1).1.symm
  have hpre : IsPreBrownianReal X P := by
    refine hgp.isPreBrownianReal_of_covariance hmean fun s t hst => ?_
    have ms := (hgp.hasGaussianLaw_eval s).memLp_two
    have mt := (hgp.hasGaussianLaw_eval t).memLp_two
    rw [covariance_eq_sub ms mt, hmean, zero_mul, sub_zero]
    have h1 : ∫ ω, (X s * X t) ω ∂P = ⟪W (initialSegment s), W (initialSegment t)⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hXe s, hXe t] with ω a b
      simp [a, b, mul_comm]
    rw [h1, W.inner_map_map, inner_initialSegment, min_eq_left hst]
  exact ⟨Ω, mΩ, P, hP, X, hXm, hpre⟩

end ConditionalDriftTestPower
