/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Defs
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The metric on power curves

On curves with values in `[0, 1]` the series that defines `curveDist` converges, and convergence for
`curveDist` is convergence in the compact-open topology.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The supremum of `|p - q|` over `[0, l + 1]`. -/
noncomputable def curveSup (l : ℕ) (p q : C(ℝ≥0, ℝ)) : ℝ :=
  ⨆ τ : Set.Icc (0 : ℝ≥0) ((l : ℝ≥0) + 1), |p τ - q τ|

theorem curveDist_eq (p q : C(ℝ≥0, ℝ)) :
    curveDist p q = ∑' l : ℕ, (1 / 2 : ℝ) ^ (l + 1) * curveSup l p q := rfl

theorem nonempty_window (l : ℕ) : Nonempty (Set.Icc (0 : ℝ≥0) ((l : ℝ≥0) + 1)) :=
  ⟨⟨0, by simp⟩⟩

theorem abs_sub_le_one {p q : C(ℝ≥0, ℝ)} (hp : p ∈ curveSpace) (hq : q ∈ curveSpace) (τ : ℝ≥0) :
    |p τ - q τ| ≤ 1 :=
  abs_le.2 ⟨by linarith [(hp τ).1, (hq τ).2], by linarith [(hp τ).2, (hq τ).1]⟩

theorem curveSup_nonneg (l : ℕ) (p q : C(ℝ≥0, ℝ)) : 0 ≤ curveSup l p q :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem curveSup_le {l : ℕ} {p q : C(ℝ≥0, ℝ)} {r : ℝ}
    (h : ∀ τ ≤ (l : ℝ≥0) + 1, |p τ - q τ| ≤ r) : curveSup l p q ≤ r := by
  have := nonempty_window l
  exact ciSup_le fun τ => h τ.1 τ.2.2

theorem abs_sub_le_curveSup {p q : C(ℝ≥0, ℝ)} (hp : p ∈ curveSpace) (hq : q ∈ curveSpace) (l : ℕ)
    {τ : ℝ≥0} (hτ : τ ≤ (l : ℝ≥0) + 1) : |p τ - q τ| ≤ curveSup l p q :=
  le_ciSup (f := fun τ : Set.Icc (0 : ℝ≥0) ((l : ℝ≥0) + 1) => |p τ - q τ|)
    ⟨1, by rintro _ ⟨τ, rfl⟩; exact abs_sub_le_one hp hq _⟩ ⟨τ, bot_le, hτ⟩

theorem summable_weights : Summable fun l : ℕ => (1 / 2 : ℝ) ^ (l + 1) :=
  (summable_nat_add_iff 1).2 summable_geometric_two

theorem summable_curveDist {p q : C(ℝ≥0, ℝ)} (hp : p ∈ curveSpace) (hq : q ∈ curveSpace) :
    Summable fun l : ℕ => (1 / 2 : ℝ) ^ (l + 1) * curveSup l p q := by
  refine Summable.of_nonneg_of_le (fun l => mul_nonneg (by positivity) (curveSup_nonneg _ _ _))
    (fun l => ?_) summable_weights
  exact mul_le_of_le_one_right (by positivity) (curveSup_le fun τ _ => abs_sub_le_one hp hq τ)

theorem curveSup_le_curveDist {p q : C(ℝ≥0, ℝ)} (hp : p ∈ curveSpace) (hq : q ∈ curveSpace)
    (l : ℕ) : curveSup l p q ≤ 2 ^ (l + 1) * curveDist p q := by
  have h := (summable_curveDist hp hq).le_tsum l
    fun k _ => mul_nonneg (by positivity) (curveSup_nonneg _ _ _)
  rw [← curveDist_eq] at h
  calc curveSup l p q = 2 ^ (l + 1) * ((1 / 2 : ℝ) ^ (l + 1) * curveSup l p q) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := by gcongr

/-- On `curveSpace`, the metric `curveDist` induces the compact-open topology. -/
theorem tendsto_iff_curveDist {ι : Type*} {F : Filter ι} {p : ι → C(ℝ≥0, ℝ)} {q : C(ℝ≥0, ℝ)}
    (hp : ∀ i, p i ∈ curveSpace) (hq : q ∈ curveSpace) :
    Tendsto p F (𝓝 q) ↔ Tendsto (fun i => curveDist (p i) q) F (𝓝 0) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  constructor
  · intro h
    have hl : ∀ l : ℕ, Tendsto (fun i => curveSup l (p i) q) F (𝓝 0) := by
      intro l
      have h1 := Metric.tendstoUniformlyOn_iff.1 (h (Set.Icc 0 ((l : ℝ≥0) + 1)) isCompact_Icc)
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h1 (ε / 2) (half_pos hε)] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (curveSup_nonneg _ _ _)]
      refine (curveSup_le fun τ hτ => ?_).trans_lt (half_lt_self hε)
      have := hi τ ⟨bot_le, hτ⟩
      rw [dist_comm, Real.dist_eq] at this
      exact this.le
    have := tendsto_tsum_of_dominated_convergence (𝓕 := F)
      (f := fun i l => (1 / 2 : ℝ) ^ (l + 1) * curveSup l (p i) q) (g := fun _ => 0)
      summable_weights (fun l => by simpa using (hl l).const_mul ((1 / 2 : ℝ) ^ (l + 1)))
      (Eventually.of_forall fun i l => by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (by positivity) (curveSup_nonneg _ _ _))]
        exact mul_le_of_le_one_right (by positivity)
          (curveSup_le fun τ _ => abs_sub_le_one (hp i) hq τ))
    simpa [curveDist_eq] using this
  · intro h K hK
    obtain ⟨b, hb⟩ := hK.bddAbove
    obtain ⟨l, hl⟩ := exists_nat_ge b
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun i => 2 ^ (l + 1) * curveDist (p i) q) F (𝓝 0) := by
      simpa using h.const_mul ((2 : ℝ) ^ (l + 1))
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with i hi τ hτ
    rw [dist_comm, Real.dist_eq]
    exact ((abs_sub_le_curveSup (hp i) hq l (((hb hτ).trans hl).trans (by simp))).trans
      (curveSup_le_curveDist (hp i) hq l)).trans_lt hi

end ConditionalDriftTestPower
