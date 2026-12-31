/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.HedgeCoef

/-!
# Linear parts and remainders along a sequence of Gaussian steps
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory ProbabilityTheory Filter Topology StepDensity
open scoped ENNReal NNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {J : Finset ι} {F : ℕ → MeasurableSpace Ω} {Δ : ℕ → ι → Ω → ℝ} {v : ℕ → ι → ℝ≥0} {D : Ω → ℝ}

/-- The coefficient of `D` at step `k`. -/
noncomputable def bb (F : ℕ → MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (J : Finset ι) (Δ : ℕ → ι → Ω → ℝ) (v : ℕ → ι → ℝ≥0) (D : Ω → ℝ) (k : ℕ) : ι → Ω → ℝ :=
  coef (F k) P J (Δ k) (v k) D

/-- The part of the increment of the conditional means of `D` at step `k` that is not linear. -/
noncomputable def rr (F : ℕ → MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (J : Finset ι) (Δ : ℕ → ι → Ω → ℝ) (v : ℕ → ι → ℝ≥0) (D : Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (P[D | F (k + 1)]) ω - (P[D | F k]) ω - lin J (bb F P J Δ v D k) (Δ k) ω

omit [IsProbabilityMeasure P] in
theorem memLp_cond (hD : MemLp D 2 P) (k : ℕ) : MemLp (P[D | F k]) 2 P := hD.condExp one_le_two

omit [IsProbabilityMeasure P] in
theorem measurable_cond (k : ℕ) : Measurable[F k] (P[D | F k]) :=
  stronglyMeasurable_condExp.measurable

theorem memLp_linb (h : IsNoise F P J Δ v) (hD : MemLp D 2 P) (k : ℕ) :
    MemLp (lin J (bb F P J Δ v D k) (Δ k)) 2 P :=
  (h.step k).memLp_lin (measurable_coef' D) (memLp_coef (h.step k) hD)

theorem memLp_rr (h : IsNoise F P J Δ v) (hD : MemLp D 2 P) (k : ℕ) :
    MemLp (rr F P J Δ v D k) 2 P :=
  ((memLp_cond hD (k + 1)).sub (memLp_cond hD k)).sub (memLp_linb h hD k)

theorem cond_mul (h : IsNoise F P J Δ v) (hD : MemLp D 2 P) (k : ℕ) {H : Ω → ℝ}
    (hH : Measurable[F k] H) (hi : MemLp H 2 P) :
    ∫ ω, (P[D | F k]) ω * H ω ∂P = ∫ ω, D ω * H ω ∂P :=
  (integral_condExp_mul (h.step k).le (hD.integrable one_le_two) hH (int_mul hD hi)).symm

theorem integral_rr_mul (h : IsNoise F P J Δ v) (hD : MemLp D 2 P) (k : ℕ) {H : Ω → ℝ}
    (hi : MemLp H 2 P) : ∫ ω, rr F P J Δ v D k ω * H ω ∂P =
      ∫ ω, (P[D | F (k + 1)]) ω * H ω ∂P - ∫ ω, (P[D | F k]) ω * H ω ∂P -
        ∫ ω, lin J (bb F P J Δ v D k) (Δ k) ω * H ω ∂P := by
  simp only [rr, sub_mul]
  have i1 := int_mul (memLp_cond (F := F) hD (k + 1)) hi
  have i2 := int_mul (memLp_cond (F := F) hD k) hi
  rw [integral_sub (i1.sub' i2) (int_mul (memLp_linb h hD k) hi), integral_sub i1 i2]

/-- The remainder is orthogonal to the past. -/
theorem rr_past (h : IsNoise F P J Δ v) (hD : MemLp D 2 P) (k : ℕ) {H : Ω → ℝ}
    (hH : Measurable[F k] H) (hi : MemLp H 2 P) : ∫ ω, rr F P J Δ v D k ω * H ω ∂P = 0 := by
  rw [integral_rr_mul h hD k hi, cond_mul h hD k hH hi,
    cond_mul h hD (k + 1) (hH.mono (h.mono k.le_succ) le_rfl) hi]
  have := (h.step k).integral_lin (measurable_coef' (m := F k) (P := P) (J := J) (Δ := Δ k)
    (v := v k) D) (memLp_coef (h.step k) hD) hH hi
  simp only [mul_comm (H _)] at this
  rw [bb, this]
  ring

/-- The remainder is orthogonal to the step with coefficients from the past. -/
theorem rr_lin (h : IsNoise F P J Δ v) (hD : MemLp D 2 P) (k : ℕ) {a : ι → Ω → ℝ}
    (ha : ∀ z, Measurable[F k] (a z)) (hi : ∀ z, MemLp (a z) 2 P) :
    ∫ ω, rr F P J Δ v D k ω * lin J a (Δ k) ω ∂P = 0 := by
  have h1 : ∀ z ∈ J, ∫ ω, rr F P J Δ v D k ω * (a z ω * Δ k z ω) ∂P = 0 := by
    intro z hz
    have hL := (h.step k).memLp_mul hz (ha z) (hi z)
    have hm : Measurable[F (k + 1)] fun ω => a z ω * Δ k z ω :=
      ((ha z).mono (h.mono k.le_succ) le_rfl).mul (h.adapted k z)
    rw [integral_rr_mul h hD k hL, cond_mul h hD (k + 1) hm hL,
      integral_coef' (h.step k) hD hz (ha z) (hi z),
      show bb F P J Δ v D k = coef (F k) P J (Δ k) (v k) D from rfl,
      (h.step k).integral_lin_mul_entry (measurable_coef' D) (memLp_coef (h.step k) hD) (ha z)
        (hi z) hz]
    have h2 := ((h.step k).entry_mean hz (H := fun ω => (P[D | F k]) ω * a z ω)
      ((measurable_cond k).mul (ha z)) (int_mul (memLp_cond hD k) (hi z))).2
    simp only [mul_assoc] at h2
    rw [h2]
    ring
  have hI : ∀ z ∈ J, Integrable (fun ω => rr F P J Δ v D k ω * (a z ω * Δ k z ω)) P :=
    fun z hz => int_mul (memLp_rr h hD k) ((h.step k).memLp_mul hz (ha z) (hi z))
  simp only [lin, Finset.mul_sum]
  rw [integral_finsetSum _ hI]
  exact Finset.sum_eq_zero h1

/-- A constant plus the first `n` steps, with square-integrable coefficients from the past, is
measurable for the past `F n` before step `n` and square integrable. -/
theorem sum_lin (h : IsNoise F P J Δ v) {β : ℕ → ι → Ω → ℝ} (hβ : ∀ k z, Measurable[F k] (β k z))
    (hβi : ∀ k z, MemLp (β k z) 2 P) (c : ℝ) (n : ℕ) :
    Measurable[F n] (fun ω => c + ∑ k ∈ Finset.range n, lin J (β k) (Δ k) ω) ∧
      MemLp (fun ω => c + ∑ k ∈ Finset.range n, lin J (β k) (Δ k) ω) 2 P := by
  constructor
  · refine measurable_const.add (Finset.measurable_fun_sum _ fun k hk => ?_)
    exact (h.lin_adapted (hβ k)).mono (h.mono (Finset.mem_range.1 hk)) le_rfl
  · exact (memLp_const c).add (memLp_finsetSum _ fun k _ => (h.step k).memLp_lin (hβ k) (hβi k))

/-- The mean squared distance of `D` to a constant plus a sum of steps bounds a sum over the steps.
Its terms are the mean squared remainder of `D` and the mean squared differences between the
coefficients of `D` and those of the sum, weighted by the variances `v k z`. -/
theorem bessel (h : IsNoise F P J Δ v) (hD : MemLp D 2 P) {β : ℕ → ι → Ω → ℝ}
    (hβ : ∀ k z, Measurable[F k] (β k z)) (hβi : ∀ k z, MemLp (β k z) 2 P) (c : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (∫ ω, rr F P J Δ v D k ω ^ 2 ∂P +
        ∑ z ∈ J, v k z * ∫ ω, (bb F P J Δ v D k z ω - β k z ω) ^ 2 ∂P) ≤
      ∫ ω, (D ω - (c + ∑ k ∈ Finset.range n, lin J (β k) (Δ k) ω)) ^ 2 ∂P := by
  set X : ℕ → Ω → ℝ := fun n ω => c + ∑ k ∈ Finset.range n, lin J (β k) (Δ k) ω with hX
  have hXm := fun n => (sum_lin h hβ hβi c n).1
  have hXi := fun n => (sum_lin h hβ hβi c n).2
  set Y : ℕ → Ω → ℝ := fun n ω => (P[D | F n]) ω - X n ω with hY
  have hYm : ∀ n, Measurable[F n] (Y n) := fun n => (measurable_cond n).sub (hXm n)
  have hYi : ∀ n, MemLp (Y n) 2 P := fun n => (memLp_cond hD n).sub (hXi n)
  have hstep : ∀ k, ∫ ω, Y (k + 1) ω ^ 2 ∂P = ∫ ω, Y k ω ^ 2 ∂P + (∫ ω, rr F P J Δ v D k ω ^ 2 ∂P +
      ∑ z ∈ J, v k z * ∫ ω, (bb F P J Δ v D k z ω - β k z ω) ^ 2 ∂P) := by
    intro k
    set a : ι → Ω → ℝ := fun z ω => bb F P J Δ v D k z ω - β k z ω with ha
    have ham : ∀ z, Measurable[F k] (a z) := fun z => (measurable_coef' D z).sub (hβ k z)
    have hai : ∀ z, MemLp (a z) 2 P := fun z => (memLp_coef (h.step k) hD z).sub (hβi k z)
    have hL := (h.step k).memLp_lin ham hai
    have hr := memLp_rr h hD k
    have e : ∀ ω, Y (k + 1) ω ^ 2 = (Y k ω ^ 2 + (rr F P J Δ v D k ω ^ 2 +
        lin J a (Δ k) ω * lin J a (Δ k) ω)) + (2 * (rr F P J Δ v D k ω * Y k ω) +
          (2 * (Y k ω * lin J a (Δ k) ω) + 2 * (rr F P J Δ v D k ω * lin J a (Δ k) ω))) := by
      intro ω
      have e1 : lin J a (Δ k) ω = lin J (bb F P J Δ v D k) (Δ k) ω - lin J (β k) (Δ k) ω := by
        simp only [lin, ha, sub_mul, Finset.sum_sub_distrib]
      have e2 : Y (k + 1) ω = Y k ω + rr F P J Δ v D k ω + lin J a (Δ k) ω := by
        rw [e1]
        simp only [hY, hX, Finset.sum_range_succ, rr]
        ring
      rw [e2]
      ring
    have i1 := (hYi k).integrable_sq
    have i2 := hr.integrable_sq
    have i3 := int_mul hL hL
    have i4 := (int_mul hr (hYi k)).const_mul 2
    have i5 := (int_mul (hYi k) hL).const_mul 2
    have i6 := (int_mul hr hL).const_mul 2
    simp only [e]
    rw [integral_add (i1.fun_add (i2.fun_add i3)) (i4.fun_add (i5.fun_add i6)),
      integral_add i1 (i2.fun_add i3), integral_add i2 i3, integral_add i4 (i5.fun_add i6),
      integral_add i5 i6, integral_const_mul, integral_const_mul, integral_const_mul,
      rr_past h hD k (hYm k) (hYi k), rr_lin h hD k ham hai,
      (h.step k).integral_lin ham hai (hYm k) (hYi k),
      (h.step k).integral_lin_mul_lin ham hai ham hai]
    simp only [← sq, mul_zero, add_zero]
    rfl
  have hsum : ∀ n, ∑ k ∈ Finset.range n, (∫ ω, rr F P J Δ v D k ω ^ 2 ∂P +
      ∑ z ∈ J, v k z * ∫ ω, (bb F P J Δ v D k z ω - β k z ω) ^ 2 ∂P) ≤ ∫ ω, Y n ω ^ 2 ∂P := by
    intro n
    induction n with
    | zero => simpa using integral_nonneg fun ω => sq_nonneg (Y 0 ω)
    | succ n ih =>
      rw [Finset.sum_range_succ, hstep]
      linarith
  refine (hsum n).trans ?_
  have hW : MemLp (fun ω => D ω - (P[D | F n]) ω) 2 P := hD.sub (memLp_cond hD n)
  have e : ∀ ω, (D ω - X n ω) ^ 2 = Y n ω ^ 2 + ((D ω - (P[D | F n]) ω) ^ 2 +
      2 * ((D ω - (P[D | F n]) ω) * Y n ω)) := fun ω => by simp only [hY]; ring
  have h0 : ∫ ω, (D ω - (P[D | F n]) ω) * Y n ω ∂P = 0 := by
    simp only [sub_mul]
    rw [integral_sub (int_mul hD (hYi n)) (int_mul (memLp_cond hD n) (hYi n)),
      cond_mul h hD n (hYm n) (hYi n), sub_self]
  change _ ≤ ∫ ω, (D ω - X n ω) ^ 2 ∂P
  simp only [e]
  rw [integral_add (hYi n).integrable_sq (hW.integrable_sq.fun_add ((int_mul hW (hYi n)).const_mul 2)),
    integral_add hW.integrable_sq ((int_mul hW (hYi n)).const_mul 2), integral_const_mul, h0]
  have : 0 ≤ ∫ ω, (D ω - (P[D | F n]) ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

end Hedge

end ConditionalDriftTestPower
