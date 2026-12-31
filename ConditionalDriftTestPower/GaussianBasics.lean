/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.EndpointClock
public import ConditionalDriftTestPower.Normal

/-!
# Basic facts about the Gaussian path model

Laws of single path values, constant simple fields and the size constraint at the zero field.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞}

theorem clock_zero (lam : ℝ≥0∞) (j : ℕ) : clock lam j 0 = 0 := by simp [clock]

theorem measurable_path (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (a : Score) (j : Channel lam)
    (x : ℝ) : Measurable (S.path lam a j x) := S.measurable _ _

theorem pathSigma_le (S : GaussianPaths.{u}) (lam : ℝ≥0∞) : S.pathSigma lam ≤ S.mΩ :=
  iSup_le fun a => iSup_le fun j => iSup_le fun x => (measurable_path S lam a j x).comap_le

theorem measurable_path_pathSigma (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (a : Score)
    (j : Channel lam) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Measurable[S.pathSigma lam] (S.path lam a j x) := by
  refine measurable_iff_comap_le.2 ?_
  exact le_iSup_of_le a (le_iSup_of_le j (le_iSup_of_le ⟨x, hx⟩ le_rfl))

theorem path_law (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (a : Score) (j : Channel lam) (x : ℝ) :
    HasLaw (S.path lam a j x) (gaussianReal 0 (clock lam j.1 x)) S.P :=
  (S.brownian (a, j.1)).toIsPreBrownianReal.hasLaw_eval _

theorem path_zero_ae (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (a : Score) (j : Channel lam) :
    S.path lam a j 0 =ᵐ[S.P] fun _ => 0 := by
  have h := (S.brownian (a, j.1)).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [h] with ω hω
  rw [GaussianPaths.path, clock_zero, hω]

theorem path_one_law_endpoint (S : GaussianPaths.{u}) (h : lam = 0 ∨ lam = ⊤) (a : Score)
    (j : Channel lam) : HasLaw (S.path lam a j 1) (gaussianReal 0 1) S.P := by
  have e : clock lam j.1 1 = 1 := by
    rw [← NNReal.coe_inj, clock_endpoint h]; simp
  have := path_law S lam a j 1
  rwa [e] at this

/-- A standard normal variable takes values in `(x, y]` with positive probability when `x < y`. -/
theorem normal_Ioc_pos {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) {x y : ℝ} (h : x < y) : P (X ⁻¹' Set.Ioc x y) ≠ 0 := by
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioc, hX.map_eq]
  intro h0
  have := gaussian_Ioc_pos h
  rw [measureReal_def, h0] at this
  simp at this

theorem not_bounded_of_normal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) (C : ℝ) : ¬ ∀ᵐ ω ∂P, X ω ≤ C := by
  intro h
  refine normal_Ioc_pos hX (lt_add_one C) (measure_mono_null (fun ω hω => ?_) (ae_iff.1 h))
  exact not_le.2 hω.1

/-- A bounded continuous function of no process value: every constant is a past cylinder. -/
theorem isPastCylinder_const (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (t c : ℝ) :
    S.IsPastCylinder lam t fun _ => c :=
  ⟨0, Fin.elim0, fun i => i.elim0, Fin.elim0, BoundedContinuousFunction.const _ c,
    fun i => i.elim0, fun _ => rfl⟩

/-- The simple field that equals `c` on all of `(0, 1]` in the channels of `s`. -/
noncomputable def constField (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (s : Finset (Channel lam))
    (c : ℝ) : SimpleField S lam where
  size := 1
  time := ![0, 1]
  time_zero := rfl
  time_last := rfl
  time_strictMono := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp
  supp := s
  coeff := fun _ _ _ => c
  coeff_past := fun _ _ => isPastCylinder_const S lam _ c

theorem constField_integral (s : Finset (Channel lam)) (c : ℝ) (a : Score) (ω : S.Ω) :
    (constField S lam s c).integral a ω =
      ∑ j ∈ s, c * (S.path lam a j 1 ω - S.path lam a j 0 ω) :=
  Fin.sum_univ_one fun i : Fin 1 => ∑ j ∈ s, c * (S.path lam a j ((![0, 1] : Fin 2 → ℝ) i.succ) ω -
    S.path lam a j ((![0, 1] : Fin 2 → ℝ) i.castSucc) ω)

theorem constField_energy (s : Finset (Channel lam)) (c : ℝ) (ω : S.Ω) :
    (constField S lam s c).energy ω = ∑ j ∈ s, c ^ 2 * (clock lam j.1 1 : ℝ) := by
  refine (Fin.sum_univ_one fun i : Fin 1 => ∑ j ∈ s, c ^ 2 *
    ((clock lam j ((![0, 1] : Fin 2 → ℝ) i.succ) : ℝ) -
      clock lam j ((![0, 1] : Fin 2 → ℝ) i.castSucc))).trans ?_
  simp [clock_zero]

theorem nullDensity_empty (ω : S.Ω) :
    nullDensity (constField S lam ∅ 0) (constField S lam ∅ 0) ω = 1 := by
  simp [nullDensity, constField_integral, constField_energy]

theorem constField_empty_isBounded (ζ : ℝ) : (constField S lam ∅ 0).IsBounded ζ :=
  fun _ j hj => absurd hj (Finset.notMem_empty j)

/-- The zero field gives the reference measure, so a feasible test has mean at most `α`. -/
theorem IsFeasible.integral_le {α ζ : ℝ} {f : S.Ω → ℝ} (h : S.IsFeasible α ζ lam f) :
    ∫ ω, f ω ∂S.P ≤ α := by
  have := h.2.2 (constField S lam ∅ 0) (constField S lam ∅ 0) (constField_empty_isBounded ζ)
  simpa only [nullDensity_empty, mul_one] using this

theorem isFeasible_zero {α : ℝ} (hα : 0 ≤ α) (ζ : ℝ) : S.IsFeasible α ζ lam fun _ => 0 := by
  refine ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, fun u w _ => ?_⟩
  simpa using hα

theorem altDensity_zero (ρ : ℝ) (ω : S.Ω) : S.altDensity lam ρ 0 ω = 1 := by
  simp [GaussianPaths.altDensity]

/-- Every Gaussian power curve is at most `α` at strength zero. -/
theorem region_zero_le {α ζ ρ : ℝ} {p : C(ℝ≥0, ℝ)} (hp : p ∈ S.region α ζ lam ρ) : p 0 ≤ α := by
  obtain ⟨f, hf, h⟩ := hp
  rw [h 0]
  simpa only [altDensity_zero, mul_one] using IsFeasible.integral_le hf

/-- At an extreme density the mean-square sum over channels is the value of the only channel. -/
theorem endSum_endpoint (h : lam = 0 ∨ lam = ⊤) (a : Score) :
    S.endSum lam a =ᵐ[S.P] S.path lam a ⟨1, le_rfl, fun _ => rfl⟩ 1 := by
  let _ : Unique (Channel lam) := ⟨⟨⟨1, le_rfl, fun _ => rfl⟩⟩, channel_endpoint h⟩
  rw [GaussianPaths.endSum, tsum_fintype, Fintype.sum_unique]
  exact MemLp.coeFn_toLp _

theorem driftBound_nonneg {ζ : ℝ} (hζ : 0 ≤ ζ) (lam : ℝ≥0∞) (j : ℕ) : 0 ≤ driftBound ζ lam j := by
  rw [driftBound]
  split_ifs <;> positivity

end ConditionalDriftTestPower
