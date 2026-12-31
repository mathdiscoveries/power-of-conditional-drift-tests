/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.StepDensityNoise

/-!
# Exponential densities of step fields
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {p : Grid}

/-- Any two simple fields are given by one step field on a grid through prescribed times. -/
theorem exists_stepField (u w : SimpleField S lam) (F : Finset ℝ) (hF : ∀ x ∈ F, x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (p : Grid) (v : StepField S lam p), (∀ x ∈ F, ∃ i, p.time i = x) ∧
      (∀ ω, v.density ω = nullDensity u w ω) ∧
      (∀ ζ, 0 ≤ ζ → u.IsBounded ζ → ∀ i j ω, |v.coeff i (.price, j) ω| ≤ driftBound ζ lam j.1) := by
  classical
  obtain ⟨p, hp⟩ := StepDensity.exists_grid
    (F ∪ (Finset.univ.image u.time ∪ Finset.univ.image w.time)) (by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with hx | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hF x hx
      · exact StepDensity.time_mem (StepDensity.gridOf u) i
      · exact StepDensity.time_mem (StepDensity.gridOf w) i)
  have hu : StepDensity.Refines p (StepDensity.gridOf u) := fun i =>
    hp (u.time i) (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hw : StepDensity.Refines p (StepDensity.gridOf w) := fun i =>
    hp (w.time i) (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  refine ⟨p, StepDensity.join u w hu hw, fun x hx => hp x (by simp [hx]), fun ω => ?_,
    fun ζ hζ hb i j ω => ?_⟩
  · rw [StepField.density, StepDensity.join_integral, StepDensity.join_energy, nullDensity]
  · by_cases hj : j ∈ u.supp
    · simpa [StepDensity.join, StepDensity.joinCoeff, hj] using hb _ j hj ω
    · simpa [StepDensity.join, StepDensity.joinCoeff, hj] using driftBound_nonneg hζ lam j

theorem memLp_density (v : StepField S lam p) : MemLp v.density 2 S.P := by
  rw [show v.density = _ from funext (StepDensity.density_eq v subset_rfl)]
  exact (StepDensity.isNoise S lam p v.supp).memLp_dens (StepDensity.measurable_ext v)
    (StepDensity.quad_ext_bdd v _) _

theorem integral_density (v : StepField S lam p) : ∫ ω, v.density ω ∂S.P = 1 := by
  simp only [StepDensity.density_eq v subset_rfl]
  exact (StepDensity.isNoise S lam p v.supp).integral_dens (StepDensity.measurable_ext v)
    (StepDensity.quad_ext_bdd v _) _

/-- Against a factor from the past of a grid time, only the earlier coefficients matter. -/
theorem integral_past_mul_density (v v' : StepField S lam p) (i₀ : Fin (p.size + 1))
    (h : ∀ i : Fin p.size, i.castSucc < i₀ → ∀ z ω, v.coeff i z ω = v'.coeff i z ω) {H : S.Ω → ℝ}
    (hH : Measurable[S.pastPaths lam (p.time i₀)] H) (hb : ∃ C : ℝ, ∀ ω, |H ω| ≤ C) :
    ∫ ω, H ω * v.density ω ∂S.P = ∫ ω, H ω * v'.density ω ∂S.P := by
  classical
  have hN := StepDensity.isNoise S lam p (v.supp ∪ v'.supp)
  rw [← StepDensity.tm_eq] at hH
  simp only [StepDensity.density_eq v (Finset.subset_union_left (s₂ := v'.supp)),
    StepDensity.density_eq v' (Finset.subset_union_right (s₁ := v.supp))]
  rw [hN.integral_mul_dens (StepDensity.measurable_ext v) (StepDensity.quad_ext_bdd v _)
      (Nat.lt_succ_iff.1 i₀.2) hH hb,
    hN.integral_mul_dens (StepDensity.measurable_ext v') (StepDensity.quad_ext_bdd v' _)
      (Nat.lt_succ_iff.1 i₀.2) hH hb]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  refine congrArg (H ω * ·) (StepDensity.dens_congr (fun k hk z ω => ?_) ω)
  have hkp : k < p.size := hk.trans_le (Nat.lt_succ_iff.1 i₀.2)
  rw [StepDensity.ext_fin v ⟨k, hkp⟩, StepDensity.ext_fin v' ⟨k, hkp⟩]
  exact h ⟨k, hkp⟩ hk z ω

theorem memLp_nullDensity (u w : SimpleField S lam) : MemLp (nullDensity u w) 2 S.P := by
  obtain ⟨p, v, -, h, -⟩ := exists_stepField u w ∅ (by simp)
  rw [show nullDensity u w = v.density from funext fun ω => (h ω).symm]
  exact memLp_density v

theorem integral_nullDensity (u w : SimpleField S lam) : ∫ ω, nullDensity u w ω ∂S.P = 1 := by
  obtain ⟨p, v, -, h, -⟩ := exists_stepField u w ∅ (by simp)
  rw [show nullDensity u w = v.density from funext fun ω => (h ω).symm]
  exact integral_density v

end ConditionalDriftTestPower
