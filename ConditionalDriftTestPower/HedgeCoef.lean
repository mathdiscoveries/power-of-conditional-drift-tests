/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.HedgeTotal
public import ConditionalDriftTestPower.StepDensitySeq
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The linear part of a square-integrable function on a Gaussian step
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory ProbabilityTheory Filter Topology StepDensity
open scoped ENNReal NNReal

theorem meas_lt {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {ω | f ω < g ω} := measurableSet_lt hf hg

theorem meas_le {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {ω | f ω ≤ g ω} := measurableSet_le hf hg

theorem meas_ite {Ω : Type*} {m : MeasurableSpace Ω} {A : Set Ω} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => if ω ∈ A then f ω else g ω := Measurable.ite hA hf hg

theorem meas_abs {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable f) :
    Measurable fun ω => |f ω| := continuous_abs.measurable.comp hf

variable {Ω ι : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {J : Finset ι}

omit [IsProbabilityMeasure P] in
/-- A measurable function is square integrable if its truncations are bounded in `L²`. -/
theorem memLp_of_trunc {b : Ω → ℝ} (hb : Measurable b) {K : ℝ}
    (h : ∀ N : ℕ, Integrable (fun ω => (if |b ω| ≤ N then b ω else 0) ^ 2) P ∧
      ∫ ω, (if |b ω| ≤ N then b ω else 0) ^ 2 ∂P ≤ K) : MemLp b 2 P := by
  refine (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).2
    ⟨(hb.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
  have hm : ∀ N : ℕ, Measurable fun ω => ENNReal.ofReal ((if |b ω| ≤ N then b ω else 0) ^ 2) :=
    fun N => ((Measurable.ite (measurableSet_le (meas_abs hb) measurable_const) hb
      measurable_const).pow_const 2).ennreal_ofReal
  have hl : ∀ ω, liminf (fun N : ℕ => ENNReal.ofReal ((if |b ω| ≤ N then b ω else 0) ^ 2)) atTop =
      ENNReal.ofReal (b ω ^ 2) := fun ω => by
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    obtain ⟨M, hM⟩ := exists_nat_ge |b ω|
    filter_upwards [eventually_ge_atTop M] with N hN
    have : |b ω| ≤ N := hM.trans (by exact_mod_cast hN)
    simp [this]
  simp only [← hl]
  refine (lintegral_liminf_le hm).trans_lt ?_
  have hle : ∀ N : ℕ, ∫⁻ ω, ENNReal.ofReal ((if |b ω| ≤ N then b ω else 0) ^ 2) ∂P ≤
      ENNReal.ofReal K := fun N => by
    rw [← ofReal_integral_eq_lintegral_ofReal (h N).1 (ae_of_all _ fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h N).2
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := K))
  refine (liminf_le_liminf (Eventually.of_forall hle)).trans ?_
  simp

theorem integral_condExp_mul (hm : m ≤ mΩ) {D h : Ω → ℝ} (hD : Integrable D P)
    (hh : Measurable[m] h) (hDh : Integrable (fun ω => D ω * h ω) P) :
    ∫ ω, D ω * h ω ∂P = ∫ ω, (P[D | m]) ω * h ω ∂P := by
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hh.stronglyMeasurable hDh hD)

variable {Δ : ι → Ω → ℝ} {v : ι → ℝ≥0}

open Classical in
/-- The coefficient of `Δ z` in the linear part of `D`. -/
noncomputable def coef (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (J : Finset ι) (Δ : ι → Ω → ℝ) (v : ι → ℝ≥0) (D : Ω → ℝ) (z : ι) (ω : Ω) : ℝ :=
  if z ∈ J then (P[fun ω => D ω * Δ z ω | m]) ω / v z else 0

omit [IsProbabilityMeasure P] in
theorem measurable_coef' (D : Ω → ℝ) (z : ι) : Measurable[m] (coef m P J Δ v D z) := by
  unfold coef
  split_ifs
  · exact stronglyMeasurable_condExp.measurable.div_const _
  · exact measurable_const

omit [IsProbabilityMeasure P] in
theorem coef_eq_zero {D : Ω → ℝ} {z : ι} (h : v z = 0) (ω : Ω) : coef m P J Δ v D z ω = 0 := by
  simp [coef, h]

theorem _root_.ConditionalDriftTestPower.StepDensity.IsStep.memLp_entry
    (h : IsStep m P J Δ v) {z : ι} (hz : z ∈ J) : MemLp (Δ z) 2 P := by
  simpa using h.memLp_mul hz (H := fun _ => 1) measurable_const (memLp_const 1)

theorem _root_.ConditionalDriftTestPower.StepDensity.IsStep.integral_sq
    (h : IsStep m P J Δ v) {z : ι} (hz : z ∈ J) {H : Ω → ℝ} (hH : Measurable[m] H)
    (hi : MemLp H 2 P) : ∫ ω, (H ω * Δ z ω) ^ 2 ∂P = v z * ∫ ω, H ω ^ 2 ∂P := by
  simpa only [mul_pow] using (h.entry_sq hz (H := fun ω => H ω ^ 2) (hH.pow_const 2)
    hi.integrable_sq).2

/-- The coefficient, tested against a square-integrable function of the past. -/
theorem integral_coef' (h : IsStep m P J Δ v) {D : Ω → ℝ} (hD : MemLp D 2 P) {z : ι} (hz : z ∈ J)
    {H : Ω → ℝ} (hH : Measurable[m] H) (hi : MemLp H 2 P) :
    ∫ ω, D ω * (H ω * Δ z ω) ∂P = v z * ∫ ω, coef m P J Δ v D z ω * H ω ∂P := by
  have hL := h.memLp_mul hz hH hi
  by_cases hv : v z = 0
  · have h1 := integral_mul_sq_le hD hL
    rw [h.integral_sq hz hH hi, hv] at h1
    simp only [NNReal.coe_zero, zero_mul, mul_zero] at h1
    rw [hv, NNReal.coe_zero, zero_mul]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  · have hv' : (v z : ℝ) ≠ 0 := by exact_mod_cast hv
    have hI : Integrable (fun ω => D ω * Δ z ω) P := int_mul hD (h.memLp_entry hz)
    have hI2 : Integrable (fun ω => (D ω * Δ z ω) * H ω) P := by
      refine (int_mul hD hL).congr (ae_of_all _ fun ω => ?_)
      simp only
      ring
    have h1 := integral_condExp_mul h.le hI hH hI2
    have e : ∀ ω, D ω * (H ω * Δ z ω) = (D ω * Δ z ω) * H ω := fun ω => by ring
    simp only [e, h1, coef, hz, ite_true]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    field_simp

theorem memLp_coef (h : IsStep m P J Δ v) {D : Ω → ℝ} (hD : MemLp D 2 P) (z : ι) :
    MemLp (coef m P J Δ v D z) 2 P := by
  by_cases hz : z ∈ J
  swap
  · have : coef m P J Δ v D z = fun _ => 0 := funext fun ω => by simp [coef, hz]
    rw [this]
    exact memLp_const 0
  by_cases hv : v z = 0
  · have : coef m P J Δ v D z = fun _ => 0 := funext fun ω => coef_eq_zero hv ω
    rw [this]
    exact memLp_const 0
  have hv' : (0 : ℝ) < v z := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hbm := measurable_coef' (m := m) (P := P) (J := J) (Δ := Δ) (v := v) D z
  refine memLp_of_trunc (hbm.mono h.le le_rfl) (K := (∫ ω, D ω ^ 2 ∂P) / v z) fun N => ?_
  set b := coef m P J Δ v D z with hb
  set H : Ω → ℝ := fun ω => if |b ω| ≤ N then b ω else 0 with hHdef
  have hHm : Measurable[m] H := by
    have hs : MeasurableSet[m] {ω | |b ω| ≤ N} :=
      meas_le (meas_abs hbm) measurable_const
    exact meas_ite hs hbm measurable_const
  have hHb : ∀ ω, |H ω| ≤ N := fun ω => by
    simp only [hHdef]
    split_ifs with h1
    · exact h1
    · simp
  have hHL : MemLp H 2 P := MemLp.of_bound (hHm.mono h.le le_rfl).aestronglyMeasurable N
    (ae_of_all _ hHb)
  refine ⟨hHL.integrable_sq, ?_⟩
  have h1 := integral_coef' h hD hz hHm hHL
  have e : ∀ ω, coef m P J Δ v D z ω * H ω = H ω ^ 2 := fun ω => by
    simp only [hHdef, ← hb]
    split_ifs <;> ring
  simp only [e] at h1
  have h2 := integral_mul_sq_le hD (h.memLp_mul hz hHm hHL)
  rw [h1, h.integral_sq hz hHm hHL] at h2
  set I := ∫ ω, H ω ^ 2 ∂P with hI
  have hI0 : 0 ≤ I := integral_nonneg fun ω => sq_nonneg _
  rw [le_div_iff₀ hv']
  rcases hI0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact integral_nonneg fun ω => sq_nonneg _
  · have h3 : 0 < (v z : ℝ) * I := mul_pos hv' h0
    have h4 : ((v z : ℝ) * I) * (v z * I) ≤ (∫ ω, D ω ^ 2 ∂P) * (v z * I) := by
      rw [← sq]
      exact h2
    have := le_of_mul_le_mul_right h4 h3
    linarith

/-- If `D` never gains from a bounded bet on the step after a proportional cost `c`, then its
coefficient is at most `c` times its conditional mean. -/
theorem abs_coef_le_of_drift (h : IsStep m P J Δ v) {D : Ω → ℝ} (hD : MemLp D 2 P)
    (hD0 : 0 ≤ᵐ[P] D) {z : ι} (hz : z ∈ J) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ g : Ω → ℝ, Measurable[m] g → (∀ ω, |g ω| ≤ 1) →
      ∫ ω, D ω * (g ω * Δ z ω - c * |g ω| * v z) ∂P ≤ 0) :
    ∀ᵐ ω ∂P, |coef m P J Δ v D z ω| ≤ c * (P[D | m]) ω := by
  have hE0 : 0 ≤ᵐ[P] P[D | m] := condExp_nonneg hD0
  by_cases hv : v z = 0
  · filter_upwards [hE0] with ω hω
    rw [coef_eq_zero hv, abs_zero]
    exact mul_nonneg hc hω
  have hv' : (0 : ℝ) < v z := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hbm := measurable_coef' (m := m) (P := P) (J := J) (Δ := Δ) (v := v) D z
  have hEm : Measurable[m] (P[D | m]) := stronglyMeasurable_condExp.measurable
  have hbL := memLp_coef h hD z
  have hEL : MemLp (P[D | m]) 2 P := hD.condExp one_le_two
  have key : ∀ s : ℝ, |s| = 1 → ∀ᵐ ω ∂P, s * coef m P J Δ v D z ω ≤ c * (P[D | m]) ω := by
    intro s hs
    set A : Set Ω := {ω | c * (P[D | m]) ω < s * coef m P J Δ v D z ω} with hA
    have hAm : MeasurableSet[m] A :=
      meas_lt (hEm.const_mul c) (hbm.const_mul s)
    set g : Ω → ℝ := A.indicator fun _ => s with hgdef
    have hgm : Measurable[m] g := measurable_const.indicator hAm
    have hg1 : ∀ ω, |g ω| = A.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
      by_cases hω : ω ∈ A <;> simp [hgdef, hω, hs]
    have hgb : ∀ ω, |g ω| ≤ 1 := fun ω => by
      rw [hg1]; exact Set.indicator_le_self' (fun _ _ => zero_le_one) ω
    have hgL : MemLp g 2 P := MemLp.of_bound (hgm.mono h.le le_rfl).aestronglyMeasurable 1
      (ae_of_all _ hgb)
    have h1 := hg g hgm hgb
    have hcgm : Measurable[m] fun ω => c * |g ω| * v z := ((meas_abs hgm).const_mul c).mul_const _
    have hcgL : MemLp (fun ω => c * |g ω| * v z) 2 P := (hgL.abs.const_mul c).mul_const _
    have e1 : ∫ ω, D ω * (g ω * Δ z ω - c * |g ω| * v z) ∂P =
        v z * ∫ ω, A.indicator (fun ω => s * coef m P J Δ v D z ω - c * (P[D | m]) ω) ω ∂P := by
      simp only [mul_sub]
      rw [integral_sub (int_mul hD (h.memLp_mul hz hgm hgL)) (int_mul hD hcgL),
        integral_coef' h hD hz hgm hgL,
        integral_condExp_mul h.le (hD.integrable one_le_two) hcgm (int_mul hD hcgL),
        ← integral_const_mul, ← integral_sub ((int_mul hbL hgL).const_mul _) (int_mul hEL hcgL),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [hg1]
      by_cases hω : ω ∈ A
      · simp only [hgdef, Set.indicator_of_mem hω]
        ring
      · simp only [hgdef, Set.indicator_of_notMem hω]
        ring
    rw [e1] at h1
    have h2 : ∫ ω, A.indicator (fun ω => s * coef m P J Δ v D z ω - c * (P[D | m]) ω) ω ∂P ≤ 0 :=
      nonpos_of_mul_nonpos_right h1 hv'
    have h3 : 0 ≤ A.indicator (fun ω => s * coef m P J Δ v D z ω - c * (P[D | m]) ω) := fun ω =>
      Set.indicator_nonneg (f := fun ω => s * coef m P J Δ v D z ω - c * (P[D | m]) ω)
        (fun ω hω => by
          have : c * (P[D | m]) ω < s * coef m P J Δ v D z ω := hω
          linarith) ω
    have hI : Integrable (A.indicator fun ω => s * coef m P J Δ v D z ω - c * (P[D | m]) ω) P :=
      (((hbL.integrable one_le_two).const_mul s).sub
        ((hEL.integrable one_le_two).const_mul c)).indicator (h.le _ hAm)
    have h4 := (integral_eq_zero_iff_of_nonneg h3 hI).1 (le_antisymm h2 (integral_nonneg h3))
    filter_upwards [h4] with ω hω
    by_contra hcon
    have hωA : ω ∈ A := not_le.1 hcon
    rw [Set.indicator_of_mem hωA] at hω
    have : c * (P[D | m]) ω < s * coef m P J Δ v D z ω := hωA
    simp only [Pi.zero_apply] at hω
    linarith
  filter_upwards [key 1 (by simp), key (-1) (by simp)] with ω h1 h2
  rw [abs_le]
  constructor <;> linarith

end Hedge

end ConditionalDriftTestPower
