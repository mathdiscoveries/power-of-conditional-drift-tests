/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.GaussRegion

/-!
# The Gaussian model is well defined
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology Wiener
open scoped ENNReal NNReal

/-- **The channel clocks have total mass one.** -/
theorem hasSum_clock (lam : ℝ≥0∞) : HasSum (fun j : Channel lam => (clock lam j.1 1 : ℝ)) 1 := by
  have := isProbabilityMeasure_clock lam
  have e : ∀ j : Channel lam, (clock lam j.1 1 : ℝ) =
      (clockMeasure lam ({j} ×ˢ Set.Ioc (0 : ℝ) 1)).toReal := fun j => by
    rw [clockMeasure_Ioc j le_rfl zero_le_one le_rfl, clock_zero]
    simp
  have h1 : ∑' j : Channel lam, clockMeasure lam ({j} ×ˢ Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [← measure_iUnion]
    · refine (prob_compl_eq_zero_iff ?_).1 (measure_mono_null ?_ (ae_iff.1 (clockMeasure_time)))
      · exact MeasurableSet.iUnion fun j => (measurableSet_singleton _).prod measurableSet_Ioc
      · intro z hz h
        exact hz (Set.mem_iUnion.2 ⟨z.1, rfl, h⟩)
    · intro i j hij
      refine Set.disjoint_left.2 fun z h1 h2 => hij ?_
      exact h1.1.symm.trans h2.1
    · exact fun j => (measurableSet_singleton _).prod measurableSet_Ioc
  have h2 := (Wiener.summable_clock lam).hasSum
  have h3 : ∑' j : Channel lam, (clock lam j.1 1 : ℝ) = 1 := by
    simp only [e]
    rw [← ENNReal.tsum_toReal_eq fun j => measure_ne_top _ _, h1, ENNReal.toReal_one]
  rwa [h3] at h2

/-- **The Gaussian model is well defined.** Let `ζ > 0`, `λ ∈ [0, ∞]` and `0 < ρ < 1`. The clocks
satisfy `∑_j A_j(1) = 1`, and the sums `∑_j B_j(1)` and `∑_j C_j(1)` converge in mean square. For
simple fields `u` and `w` with `|u_j| ≤ c_j` the density `Z(u, w)` is integrable with mean one, and
so is every `L_τ` with `τ ≥ 0`. For every `α`, the power `τ ↦ E_G[f L_τ]` of each feasible `f` is a
continuous function with values in `[0, 1]` and belongs to `𝒜^G_{λ,ρ}`, and every member of
`𝒜^G_{λ,ρ}` has values in `[0, 1]`. -/
theorem gaussian_model_well_defined.{u} (S : GaussianPaths.{u}) {ζ : ℝ} (_hζ : 0 < ζ) (lam : ℝ≥0∞)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    HasSum (fun j : Channel lam => (clock lam j.1 1 : ℝ)) 1 ∧
      (∀ a : Score, Summable fun j : Channel lam =>
        (S.memLp_two (a, j.1) (clock lam j.1 1)).toLp (S.W (a, j.1) (clock lam j.1 1))) ∧
      (∀ u w : SimpleField S lam, u.IsBounded ζ →
        Integrable (nullDensity u w) S.P ∧ ∫ ω, nullDensity u w ω ∂S.P = 1) ∧
      (∀ τ : ℝ≥0, Integrable (S.altDensity lam ρ τ) S.P ∧ ∫ ω, S.altDensity lam ρ τ ω ∂S.P = 1) ∧
      ∀ α : ℝ, S.region α ζ lam ρ ⊆ curveSpace ∧
        ∀ f : S.Ω → ℝ, S.IsFeasible α ζ lam f →
          ∃ p ∈ S.region α ζ lam ρ, ∀ τ, p τ = ∫ ω, f ω * S.altDensity lam ρ τ ω ∂S.P := by
  have hρ' : 0 ≤ ρ ∧ ρ ≤ 1 := ⟨hρ.1.le, hρ.2.le⟩
  exact ⟨hasSum_clock lam, summable_endSum S lam,
    fun u w _ => ⟨(memLp_nullDensity u w).integrable one_le_two, integral_nullDensity u w⟩,
    fun τ => ⟨(memLp_altDensity ρ τ).integrable one_le_two, integral_altDensity hρ' τ⟩,
    fun α => ⟨region_subset hρ' α ζ, fun f hf => exists_mem_region hρ' hf⟩⟩

end ConditionalDriftTestPower
