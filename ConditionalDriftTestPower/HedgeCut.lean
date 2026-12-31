/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.HedgeBessel
public import ConditionalDriftTestPower.HedgePotential

/-!
# Relative coefficients with a cut-off

For square-integrable `D` with conditional mean one at the start, we compare `P[D | F n]` with
the exponential density formed from the relative coefficients along the Gaussian steps. We set the
coefficients to zero as soon as the conditional mean falls below `δ`, a constrained coefficient
exceeds its bound in absolute value, or the conditional variance of a linear step or the sum of
these variances exceeds its bound.
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory ProbabilityTheory Filter Topology StepDensity
open scoped ENNReal NNReal

/-- The parameters of the cut-off: a lower bound `δ`, bounds `η` and `R` for one conditional variance
and for their sum, and proportional bounds `c` for the coefficients with index in `A`. -/
structure Cut (ι : Type*) where
  /-- The lower bound of the function. -/
  δ : ℝ
  /-- The bound of one conditional variance. -/
  η : ℝ
  /-- The bound of the sum of the conditional variances. -/
  R : ℝ
  /-- The constrained indices. -/
  A : Set ι
  /-- The bounds of the constrained coefficients. -/
  c : ι → ℝ
  δ_pos : 0 < δ
  η_pos : 0 < η
  η_le : η ≤ 1
  R_pos : 0 < R
  c_nonneg : ∀ z, 0 ≤ c z

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {J : Finset ι} {F : ℕ → MeasurableSpace Ω} {Δ : ℕ → ι → Ω → ℝ} {v : ℕ → ι → ℝ≥0} {D : Ω → ℝ}
  {K : Cut ι}

/-- The relative coefficients. -/
noncomputable def yy (F : ℕ → MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (J : Finset ι) (Δ : ℕ → ι → Ω → ℝ) (v : ℕ → ι → ℝ≥0) (D : Ω → ℝ) (k : ℕ) (z : ι) (ω : Ω) : ℝ :=
  bb F P J Δ v D k z ω / (P[D | F k]) ω

/-- The conditional variance of the linear step with the relative coefficients. -/
noncomputable def qq (F : ℕ → MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (J : Finset ι) (Δ : ℕ → ι → Ω → ℝ) (v : ℕ → ι → ℝ≥0) (D : Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  quad J (yy F P J Δ v D k) (v k)

/-- The event that all bounds hold in the first `n` steps. -/
def GG (F : ℕ → MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (J : Finset ι) (Δ : ℕ → ι → Ω → ℝ) (v : ℕ → ι → ℝ≥0) (D : Ω → ℝ) (K : Cut ι) (n : ℕ) : Set Ω :=
  {ω | (∀ l < n, (K.δ ≤ (P[D | F l]) ω ∧
      ∀ z ∈ J, z ∈ K.A → |bb F P J Δ v D l z ω| ≤ K.c z * (P[D | F l]) ω) ∧
        qq F P J Δ v D l ω ≤ K.η) ∧
    ∑ l ∈ Finset.range n, qq F P J Δ v D l ω ≤ K.R}

open Classical in
/-- The relative coefficients with the cut-off. -/
noncomputable def aa (F : ℕ → MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (J : Finset ι) (Δ : ℕ → ι → Ω → ℝ) (v : ℕ → ι → ℝ≥0) (D : Ω → ℝ) (K : Cut ι) (k : ℕ) (z : ι)
    (ω : Ω) : ℝ :=
  if ω ∈ GG F P J Δ v D K (k + 1) then yy F P J Δ v D k z ω else 0

omit [IsProbabilityMeasure P] in
theorem measurable_bb (k : ℕ) (z : ι) : Measurable[F k] (bb F P J Δ v D k z) := measurable_coef' D z

omit [IsProbabilityMeasure P] in
theorem measurable_yy (k : ℕ) (z : ι) : Measurable[F k] (yy F P J Δ v D k z) :=
  (measurable_bb k z).div (measurable_cond k)

omit [IsProbabilityMeasure P] in
theorem measurable_qq (k : ℕ) : Measurable[F k] (qq F P J Δ v D k) :=
  measurable_quad (measurable_yy k)

omit [IsProbabilityMeasure P] in
theorem qq_nonneg (k : ℕ) (ω : Ω) : 0 ≤ qq F P J Δ v D k ω := quad_nonneg _ _ _ _

theorem meas_forall {Ω : Type*} {m : MeasurableSpace Ω} {ι : Type*} [Countable ι] {p : ι → Ω → Prop}
    (h : ∀ i, MeasurableSet {ω | p i ω}) : MeasurableSet {ω | ∀ i, p i ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

theorem meas_imp {Ω : Type*} {m : MeasurableSpace Ω} {q : Prop} {p : Ω → Prop}
    (h : q → MeasurableSet {ω | p ω}) : MeasurableSet {ω | q → p ω} := by
  by_cases hq : q
  · simpa [hq] using h hq
  · simp [hq]

theorem meas_ball {Ω : Type*} {m : MeasurableSpace Ω} {ι : Type*} (J : Finset ι)
    {p : ι → Ω → Prop} (h : ∀ i ∈ J, MeasurableSet {ω | p i ω}) :
    MeasurableSet {ω | ∀ i ∈ J, p i ω} := by
  have : {ω | ∀ i ∈ J, p i ω} = ⋂ i ∈ J, {ω | p i ω} := by ext; simp
  rw [this]
  exact Finset.measurableSet_biInter J h

theorem meas_and {Ω : Type*} {m : MeasurableSpace Ω} {p q : Ω → Prop}
    (h : MeasurableSet {ω | p ω}) (h' : MeasurableSet {ω | q ω}) :
    MeasurableSet {ω | p ω ∧ q ω} := h.inter h'

omit [IsProbabilityMeasure P] in
theorem measurableSet_GG (h : IsNoise F P J Δ v) {n k : ℕ} (hn : n ≤ k + 1) :
    MeasurableSet[F k] (GG F P J Δ v D K n) := by
  have hle : ∀ l, l < n → F l ≤ F k := fun l hl => h.mono (by omega)
  refine meas_and (meas_forall fun l => meas_imp fun hl => meas_and (meas_and ?_ ?_) ?_) ?_
  · exact meas_le measurable_const ((measurable_cond l).mono (hle l hl) le_rfl)
  · refine meas_ball J fun z _ => meas_imp fun _ => meas_le (meas_abs ?_) ?_
    · exact (measurable_bb l z).mono (hle l hl) le_rfl
    · exact ((measurable_cond l).mono (hle l hl) le_rfl).const_mul _
  · exact meas_le ((measurable_qq l).mono (hle l hl) le_rfl) measurable_const
  · exact meas_le (Finset.measurable_fun_sum _ fun l hl =>
      (measurable_qq l).mono (hle l (Finset.mem_range.1 hl)) le_rfl) measurable_const

omit [IsProbabilityMeasure P] in
theorem GG_succ_subset (n : ℕ) : GG F P J Δ v D K (n + 1) ⊆ GG F P J Δ v D K n := by
  rintro ω ⟨h1, h2⟩
  refine ⟨fun l hl => h1 l (hl.trans n.lt_succ_self), le_trans ?_ h2⟩
  rw [Finset.sum_range_succ]
  linarith [qq_nonneg (F := F) (P := P) (J := J) (Δ := Δ) (v := v) (D := D) n ω]

omit [IsProbabilityMeasure P] in
theorem GG_anti : Antitone (GG F P J Δ v D K) := antitone_nat_of_succ_le GG_succ_subset

omit [IsProbabilityMeasure P] in
theorem measurable_aa (h : IsNoise F P J Δ v) (k : ℕ) (z : ι) :
    Measurable[F k] (aa F P J Δ v D K k z) := by
  classical
  have := meas_ite (measurableSet_GG (D := D) (K := K) h (le_refl (k + 1)))
    (measurable_yy (F := F) (P := P) (J := J) (Δ := Δ) (v := v) (D := D) k z)
    (measurable_const (a := (0 : ℝ)))
  unfold aa
  convert this

omit [IsProbabilityMeasure P] in
theorem quad_aa_of_mem {k : ℕ} {ω : Ω} (hω : ω ∈ GG F P J Δ v D K (k + 1)) :
    quad J (aa F P J Δ v D K k) (v k) ω = qq F P J Δ v D k ω := by
  simp only [quad, aa, hω, ite_true, qq]

omit [IsProbabilityMeasure P] in
theorem quad_aa_of_notMem {k : ℕ} {ω : Ω} (hω : ω ∉ GG F P J Δ v D K (k + 1)) :
    quad J (aa F P J Δ v D K k) (v k) ω = 0 := by
  simp [quad, aa, hω]

omit [IsProbabilityMeasure P] in
theorem quad_aa_le (k : ℕ) (ω : Ω) : quad J (aa F P J Δ v D K k) (v k) ω ≤ K.η := by
  by_cases hω : ω ∈ GG F P J Δ v D K (k + 1)
  · rw [quad_aa_of_mem hω]
    exact (hω.1 k k.lt_succ_self).2
  · rw [quad_aa_of_notMem hω]
    exact K.η_pos.le

omit [IsProbabilityMeasure P] in
theorem sum_quad_aa_le {n : ℕ} {ω : Ω} (hω : ω ∈ GG F P J Δ v D K n) :
    ∑ k ∈ Finset.range n, quad J (aa F P J Δ v D K k) (v k) ω ≤ K.R := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) hω.2
  exact quad_aa_of_mem (GG_anti (Finset.mem_range.1 hk) hω)

omit [IsProbabilityMeasure P] in
theorem aa_bdd (k : ℕ) (z : ι) : ∃ C : ℝ, ∀ ω, |aa F P J Δ v D K k z ω| ≤ C := by
  by_cases h0 : z ∈ J ∧ v k z ≠ 0
  · refine ⟨√(K.η / v k z), fun ω => Real.abs_le_sqrt ?_⟩
    have hv : (0 : ℝ) < v k z := by exact_mod_cast pos_iff_ne_zero.2 h0.2
    rw [le_div_iff₀ hv]
    refine le_trans ?_ (quad_aa_le (F := F) (P := P) (J := J) (Δ := Δ) (v := v) (D := D) k ω)
    exact Finset.single_le_sum (f := fun z => aa F P J Δ v D K k z ω ^ 2 * (v k z : ℝ))
      (fun z _ => by positivity) h0.1
  · refine ⟨0, fun ω => ?_⟩
    have : bb F P J Δ v D k z ω = 0 := by
      by_cases hz : z ∈ J
      · exact coef_eq_zero (by simpa [hz] using h0) ω
      · simp [bb, coef, hz]
    simp [aa, yy, this]

omit [IsProbabilityMeasure P] in
theorem abs_aa_le {k : ℕ} {z : ι} (hz : z ∈ J) (hA : z ∈ K.A) (ω : Ω) :
    |aa F P J Δ v D K k z ω| ≤ K.c z := by
  by_cases hω : ω ∈ GG F P J Δ v D K (k + 1)
  · obtain ⟨⟨h1, h2⟩, -⟩ := hω.1 k k.lt_succ_self
    have h3 := K.δ_pos.trans_le h1
    simp only [aa, hω, ite_true, yy]
    rw [abs_div, abs_of_pos h3, div_le_iff₀ h3]
    exact h2 z hz hA
  · simpa [aa, hω] using K.c_nonneg z

open Classical in
/-- The weight after `n` steps. -/
noncomputable def ww (F : ℕ → MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (J : Finset ι) (Δ : ℕ → ι → Ω → ℝ) (v : ℕ → ι → ℝ≥0) (D : Ω → ℝ) (K : Cut ι) (n : ℕ)
    (ω : Ω) : ℝ :=
  if ω ∈ GG F P J Δ v D K n then
    Real.exp (-2 * ∑ k ∈ Finset.range n, quad J (aa F P J Δ v D K k) (v k) ω) else 0

omit [IsProbabilityMeasure P] in
theorem measurable_ww (h : IsNoise F P J Δ v) {n k : ℕ} (hn : n ≤ k + 1) :
    Measurable[F k] (ww F P J Δ v D K n) := by
  classical
  have h1 : Measurable[F k] fun ω =>
      Real.exp (-2 * ∑ k ∈ Finset.range n, quad J (aa F P J Δ v D K k) (v k) ω) := by
    refine Real.measurable_exp.comp ((Finset.measurable_fun_sum _ fun l hl => ?_).const_mul _)
    have hl' := Finset.mem_range.1 hl
    exact (measurable_quad (measurable_aa h l)).mono (h.mono (by omega)) le_rfl
  have := meas_ite (measurableSet_GG (D := D) (K := K) h hn) h1 (measurable_const (a := (0 : ℝ)))
  unfold ww
  convert this

omit [IsProbabilityMeasure P] in
theorem ww_mem (n : ℕ) (ω : Ω) : 0 ≤ ww F P J Δ v D K n ω ∧ ww F P J Δ v D K n ω ≤ 1 := by
  unfold ww
  split_ifs
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range n) =>
      quad_nonneg J (aa F P J Δ v D K k) (v k) ω
    linarith
  · exact ⟨le_rfl, zero_le_one⟩

omit [IsProbabilityMeasure P] in
theorem ww_succ_le (n : ℕ) (ω : Ω) : ww F P J Δ v D K (n + 1) ω ≤
    ww F P J Δ v D K n ω * Real.exp (-2 * quad J (aa F P J Δ v D K n) (v n) ω) := by
  by_cases hω : ω ∈ GG F P J Δ v D K (n + 1)
  · have := GG_succ_subset n hω
    simp only [ww, hω, this, ite_true]
    rw [← Real.exp_add, Finset.sum_range_succ, mul_add]
  · rw [show ww F P J Δ v D K (n + 1) ω = 0 by simp [ww, hω]]
    exact mul_nonneg (ww_mem n ω).1 (Real.exp_pos _).le

omit [IsProbabilityMeasure P] in
theorem quad_aa_bdd (k : ℕ) : ∃ B : ℝ, ∀ ω, quad J (aa F P J Δ v D K k) (v k) ω ≤ B :=
  ⟨K.η, quad_aa_le k⟩

/-- A bound for the weighted integral of the squared distance between the conditional means of `D`
and the exponential density of the cut-off coefficients, plus `4 η` times the square of that
density. -/
theorem potential_bound (h : IsNoise F P J Δ v) (hD : MemLp D 2 P)
    (h0 : P[D | F 0] =ᵐ[P] fun _ => 1) (n : ℕ) :
    ∫ ω, ww F P J Δ v D K n ω *
        (((P[D | F n]) ω - dens J (aa F P J Δ v D K) Δ v n ω) ^ 2 +
          4 * K.η * dens J (aa F P J Δ v D K) Δ v n ω ^ 2) ∂P ≤
      4 * K.η + 2 * ∑ k ∈ Finset.range n, ∫ ω, rr F P J Δ v D k ω ^ 2 ∂P := by
  have hZi := h.memLp_dens (measurable_aa (D := D) (K := K) h) quad_aa_bdd
  have hZm := h.dens_adapted (measurable_aa (D := D) (K := K) h)
  induction n with
  | zero =>
    have e : ∀ᵐ ω ∂P, ww F P J Δ v D K 0 ω *
        (((P[D | F 0]) ω - dens J (aa F P J Δ v D K) Δ v 0 ω) ^ 2 +
          4 * K.η * dens J (aa F P J Δ v D K) Δ v 0 ω ^ 2) = 4 * K.η := by
      filter_upwards [h0] with ω hω
      have : ω ∈ GG F P J Δ v D K 0 := ⟨fun l hl => absurd hl (Nat.not_lt_zero l), by
        simpa using K.R_pos.le⟩
      rw [hω, dens_zero]
      simp [ww, this]
    rw [integral_congr_ae e]
    simp
  | succ n ih =>
    have hwi : Integrable (fun ω => ww F P J Δ v D K n ω *
        (((P[D | F n]) ω - dens J (aa F P J Δ v D K) Δ v n ω) ^ 2 +
          4 * K.η * dens J (aa F P J Δ v D K) Δ v n ω ^ 2)) P := by
      refine Integrable.bdd_mul (c := 1) (((memLp_cond hD n).sub (hZi n)).integrable_sq.fun_add
        ((hZi n).integrable_sq.const_mul _)) ((measurable_ww h n.le_succ).mono (h.step n).le
          le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (ww_mem n ω).1]
      exact (ww_mem n ω).2
    have := potential_step (h.step n) (measurable_aa (D := D) (K := K) h n) (aa_bdd n) K.η_le
      (quad_aa_le n) (D₀ := P[D | F n]) (D₁ := P[D | F (n + 1)])
      (Z := dens J (aa F P J Δ v D K) Δ v n) (r := rr F P J Δ v D n)
      (H := ww F P J Δ v D K (n + 1)) (w := ww F P J Δ v D K n) (measurable_cond n)
      (memLp_cond hD n) (hZm n) (hZi n) (memLp_rr h hD n) (fun g => rr_past h hD n)
      (fun b => rr_lin h hD n) (measurable_ww h le_rfl) (fun ω => (ww_mem _ ω).1)
      (fun ω => (ww_mem _ ω).2) (fun ω hω => ?_) (ww_succ_le n) hwi
    · rw [Finset.sum_range_succ]
      simp only [dens_succ]
      linarith
    · have hG : ω ∈ GG F P J Δ v D K (n + 1) := by
        by_contra hcon
        exact hω (by simp [ww, hcon])
      have hρ := K.δ_pos.trans_le (hG.1 n n.lt_succ_self).1.1
      have e : (P[D | F n]) ω * lin J (aa F P J Δ v D K n) (Δ n) ω =
          lin J (bb F P J Δ v D n) (Δ n) ω := by
        simp only [lin, Finset.mul_sum, aa, hG, ite_true, yy]
        refine Finset.sum_congr rfl fun z _ => ?_
        field_simp
      rw [mul_add, e, rr]
      ring

end Hedge

end ConditionalDriftTestPower
