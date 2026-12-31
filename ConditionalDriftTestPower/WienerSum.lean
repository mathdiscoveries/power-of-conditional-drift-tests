/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.WienerIso
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The sum over all channels

In mean square, the values at time one of all channels of one kind add up to the image of the
indicator of that kind.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Wiener

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

universe u

/-- Pairwise orthogonal vectors with summable squared norms are summable. -/
theorem summable_of_orthogonal {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : ι → H} (h : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 0)
    (hs : Summable fun i => ‖v i‖ ^ 2) : Summable v := by
  have ho : OrthogonalFamily ℝ (fun i => ↥(Submodule.span ℝ {v i}))
      fun i => (Submodule.span ℝ {v i}).subtypeₗᵢ := by
    intro i j hij x y
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 x.2
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 y.2
    show ⟪(x : H), (y : H)⟫ = 0
    rw [← ha, ← hb, real_inner_smul_left, real_inner_smul_right, h i j hij]
    simp
  exact (ho.summable_iff_norm_sq_summable
    fun i => ⟨v i, Submodule.mem_span_singleton_self (v i)⟩).2 hs

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞}

/-- The end point one. -/
abbrev one : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

theorem norm_sq_boxVec (a : Score) (j : Channel lam) :
    ‖boxVec lam (a, j, one)‖ ^ 2 = (clock lam j.1 1 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_boxVec]
  simp

theorem summable_clock (lam : ℝ≥0∞) : Summable fun j : Channel lam => (clock lam j.1 1 : ℝ) := by
  have := isProbabilityMeasure_clock lam
  have e : ∀ j : Channel lam, (clock lam j.1 1 : ℝ) =
      (clockMeasure lam ({j} ×ˢ Set.Ioc (0 : ℝ) 1)).toReal := fun j => by
    rw [clockMeasure_Ioc j le_rfl zero_le_one le_rfl, clock_zero]
    simp
  simp only [e]
  refine ENNReal.summable_toReal ?_
  rw [← measure_iUnion]
  · exact measure_ne_top _ _
  · intro i j hij
    refine Set.disjoint_left.2 fun z h1 h2 => hij ?_
    exact h1.1.symm.trans h2.1
  · exact fun j => (measurableSet_singleton _).prod measurableSet_Ioc

theorem summable_boxVec (lam : ℝ≥0∞) (a : Score) :
    Summable fun j : Channel lam => boxVec lam (a, j, one) := by
  refine summable_of_orthogonal (fun i j hij => ?_) ?_
  · rw [inner_boxVec]
    simp [hij]
  · simp only [norm_sq_boxVec]
    exact summable_clock lam

/-- The indicator of one kind of process. -/
noncomputable def kindField (lam : ℝ≥0∞) (a : Score) : Score × Channel lam × ℝ → ℝ :=
  Set.indicator {z | z.1 = a} fun _ => 1

theorem memLp_kindField (lam : ℝ≥0∞) (a : Score) : MemLp (kindField lam a) 2 (chanMeasure lam) := by
  have := isFiniteMeasure_chan lam
  exact (memLp_const 1).indicator (measurable_fst (measurableSet_singleton a)).nullMeasurableSet

theorem hasSum_boxVec (lam : ℝ≥0∞) (a : Score) :
    HasSum (fun j : Channel lam => boxVec lam (a, j, one)) ((memLp_kindField lam a).toLp _) := by
  have hs := (summable_boxVec lam a).hasSum
  convert hs using 1
  rw [← sub_eq_zero]
  refine boxVec_total lam _ fun i => ?_
  rw [inner_sub_right, sub_eq_zero]
  have h1 : HasSum (fun j : Channel lam => ⟪boxVec lam i, boxVec lam (a, j, one)⟫)
      ⟪boxVec lam i, ∑' j : Channel lam, boxVec lam (a, j, one)⟫ :=
    hs.mapL (innerSL ℝ (boxVec lam i))
  have h2 : HasSum (fun j : Channel lam => ⟪boxVec lam i, boxVec lam (a, j, one)⟫)
      ⟪boxVec lam i, boxVec lam (a, i.2.1, one)⟫ := by
    refine hasSum_single i.2.1 fun j hj => ?_
    rw [inner_boxVec, ite_eq_right fun h => hj h.2.symm]
  rw [h1.unique h2]
  simp only [boxVec]
  rw [inner_toLp_toLp, inner_toLp_toLp]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  by_cases hz : z ∈ box i.1 i.2.1 (Set.Ioc 0 i.2.2.1)
  · congr 1
    by_cases ha : z.1 = a
    · have h3 : z ∈ box a i.2.1 (Set.Ioc (0 : ℝ) 1) :=
        ⟨ha, hz.2.1, hz.2.2.1, hz.2.2.2.trans i.2.2.2.2⟩
      rw [Set.indicator_of_mem h3, kindField, Set.indicator_of_mem (show z ∈ {z | z.1 = a} from ha)]
    · have h3 : z ∉ box a i.2.1 (Set.Ioc (0 : ℝ) 1) := fun h => ha h.1
      rw [Set.indicator_of_notMem h3, kindField,
        Set.indicator_of_notMem (show z ∉ {z | z.1 = a} from ha)]
  · rw [Set.indicator_of_notMem hz, zero_mul, zero_mul]

theorem hasSum_pathVec (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (a : Score) :
    HasSum (fun j : Channel lam => pathVec S lam (a, j, one))
      (iso S lam ((memLp_kindField lam a).toLp _)) := by
  have h := (hasSum_boxVec lam a).mapL (iso S lam).toContinuousLinearMap
  refine h.congr_fun fun j => ?_
  exact (iso_boxVec S lam _).symm

theorem iso_kindField (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (a : Score) :
    iso S lam ((memLp_kindField lam a).toLp _) = S.endSum lam a :=
  (hasSum_pathVec S lam a).tsum_eq.symm

end ConditionalDriftTestPower.Wiener
