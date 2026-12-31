/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.HedgeTotal
public import ConditionalDriftTestPower.StepDensitySeq

/-!
# One step of the comparison between a positive function and an exponential density
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory ProbabilityTheory Filter Topology StepDensity
open scoped ENNReal NNReal

theorem potential_scalar {q η H w s t : ℝ} (hq : 0 ≤ q) (hqη : q ≤ η) (hη : η ≤ 1) (hH : 0 ≤ H)
    (hHw : H ≤ w * Real.exp (-2 * q)) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    H * (s * (1 + q) + 2 * t * (Real.exp q - 1 - q) + 4 * η * t * Real.exp q) ≤
      w * (s + 4 * η * t) := by
  set E := Real.exp q with hE
  have hE1 : 1 + q ≤ E := by linarith [Real.add_one_le_exp q]
  have hE2 : E - 1 - q ≤ q ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := q) (by rw [abs_of_nonneg hq]; linarith)
    exact (le_abs_self _).trans this
  have hE3 : Real.exp (-2 * q) * E ^ 2 = 1 := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
    simp
  have hη0 : 0 ≤ η := hq.trans hqη
  have h1 : 1 + q ≤ E ^ 2 := by nlinarith
  have h2 : 2 * (E - 1 - q) + 4 * η * E ≤ 4 * η * E ^ 2 := by
    have h3 : q ≤ E * (E - 1) := by nlinarith
    have h4 : η * q ≤ η * (E * (E - 1)) := mul_le_mul_of_nonneg_left h3 hη0
    nlinarith
  have h3 : s * (1 + q) + 2 * t * (E - 1 - q) + 4 * η * t * E ≤ (s + 4 * η * t) * E ^ 2 := by
    have h4 := mul_le_mul_of_nonneg_left h1 hs
    have h5 := mul_le_mul_of_nonneg_left h2 ht
    nlinarith
  have h4 : 0 ≤ s + 4 * η * t := by positivity
  calc H * (s * (1 + q) + 2 * t * (E - 1 - q) + 4 * η * t * E)
      ≤ H * ((s + 4 * η * t) * E ^ 2) := mul_le_mul_of_nonneg_left h3 hH
    _ ≤ (w * Real.exp (-2 * q)) * ((s + 4 * η * t) * E ^ 2) :=
        mul_le_mul_of_nonneg_right hHw (by positivity)
    _ = w * (s + 4 * η * t) * (Real.exp (-2 * q) * E ^ 2) := by ring
    _ = w * (s + 4 * η * t) := by rw [hE3, mul_one]

variable {Ω ι : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {J : Finset ι} {Δ : ι → Ω → ℝ} {v : ι → ℝ≥0}

/-- One step of the comparison. Where `H ≠ 0`, the value `D₁` after the step is `D₀ (1 + a Δ)` plus
a remainder `r`. The remainder is orthogonal to the past and to the linear steps with coefficients
from the past. The density `Z` is multiplied by the exponential factor of `a`. The weighted integral
of `(D - Z)² + 4 η Z²`, with weight `w` before the step and `H` after it, grows by at most `2 ∫ r²`.
-/
theorem potential_step (h : IsStep m P J Δ v) {a : ι → Ω → ℝ} (ha : ∀ z, Measurable[m] (a z))
    (hab : ∀ z, ∃ C : ℝ, ∀ ω, |a z ω| ≤ C) {η : ℝ} (hη : η ≤ 1) (hq : ∀ ω, quad J a v ω ≤ η)
    {D₀ D₁ Z r H w : Ω → ℝ} (hDm : Measurable[m] D₀) (hD : MemLp D₀ 2 P) (hZm : Measurable[m] Z)
    (hZ : MemLp Z 2 P) (hr : MemLp r 2 P)
    (hr0 : ∀ g : Ω → ℝ, Measurable[m] g → MemLp g 2 P → ∫ ω, r ω * g ω ∂P = 0)
    (hr1 : ∀ b : ι → Ω → ℝ, (∀ z, Measurable[m] (b z)) → (∀ z, MemLp (b z) 2 P) →
      ∫ ω, r ω * lin J b Δ ω ∂P = 0)
    (hHm : Measurable[m] H) (hH0 : ∀ ω, 0 ≤ H ω) (hH1 : ∀ ω, H ω ≤ 1)
    (hD1 : ∀ ω, H ω ≠ 0 → D₁ ω = D₀ ω * (1 + lin J a Δ ω) + r ω)
    (hHw : ∀ ω, H ω ≤ w ω * Real.exp (-2 * quad J a v ω))
    (hwi : Integrable (fun ω => w ω * ((D₀ ω - Z ω) ^ 2 + 4 * η * Z ω ^ 2)) P) :
    ∫ ω, H ω * ((D₁ ω - Z ω * Real.exp (lin J a Δ ω - quad J a v ω / 2)) ^ 2 +
        4 * η * (Z ω * Real.exp (lin J a Δ ω - quad J a v ω / 2)) ^ 2) ∂P ≤
      ∫ ω, w ω * ((D₀ ω - Z ω) ^ 2 + 4 * η * Z ω ^ 2) ∂P + 2 * ∫ ω, r ω ^ 2 ∂P := by
  set e : Ω → ℝ := fun ω => D₀ ω - Z ω with he
  set x : Ω → ℝ := lin J a Δ with hx
  set q : Ω → ℝ := quad J a v with hqdef
  have hem : Measurable[m] e := hDm.sub hZm
  have hei : MemLp e 2 P := hD.sub hZ
  have hHabs : ∀ ω, ‖H ω‖ ≤ 1 := fun ω => by
    rw [Real.norm_of_nonneg (hH0 ω)]
    exact hH1 ω
  have hHae : AEStronglyMeasurable H P := (hHm.mono h.le le_rfl).aestronglyMeasurable
  have mulH : ∀ {f : Ω → ℝ}, MemLp f 2 P → MemLp (fun ω => H ω * f ω) 2 P := fun {f} hf =>
    hf.mono (hHae.mul hf.aestronglyMeasurable) (ae_of_all _ fun ω => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hHabs ω))
  -- the four families of integrals
  have hA := int_mul (mulH hei) hei
  have hAm : Measurable[m] fun ω => H ω * e ω * e ω := (hHm.mul hem).mul hem
  have hB := int_mul (mulH hei) hZ
  have hBm : Measurable[m] fun ω => H ω * e ω * Z ω := (hHm.mul hem).mul hZm
  have hC := int_mul (mulH hZ) hZ
  have hCm : Measurable[m] fun ω => H ω * Z ω * Z ω := (hHm.mul hZm).mul hZm
  have k1 := h.mean ha hq hAm hA
  have k2 := h.second ha hq hAm hA
  have k3 := h.cross ha hq hBm hB
  have k4 := h.rem_sq ha hq hCm hC
  have k5 := h.dens_sq ha hq hCm hC
  have hHem : Measurable[m] fun ω => H ω * e ω := hHm.mul hem
  have hHei := mulH hei
  have k6 := hr0 _ hHem hHei
  have hbm : ∀ z, Measurable[m] fun ω => H ω * e ω * a z ω := fun z => hHem.mul (ha z)
  have hbi : ∀ z, MemLp (fun ω => H ω * e ω * a z ω) 2 P := fun z => by
    obtain ⟨C, hC⟩ := hab z
    refine (hHei.const_mul C).mono (((hbm z).mono h.le le_rfl).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [norm_mul, norm_mul C, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC ω).trans (le_abs_self C)) (norm_nonneg _)
  have k7 := hr1 _ hbm hbi
  have j6 := int_mul hr hHei
  have j7 := int_mul hr (h.memLp_lin hbm hbi)
  have hlin : ∀ ω, lin J (fun z ω => H ω * e ω * a z ω) Δ ω = H ω * e ω * x ω := fun ω => by
    simp only [lin, hx, Finset.mul_sum, mul_assoc]
  set U : Ω → ℝ := fun ω => ((H ω * e ω * e ω + 2 * (H ω * e ω * e ω * x ω)) +
      H ω * e ω * e ω * x ω ^ 2) +
      ((2 * (r ω * (H ω * e ω)) + 2 * (r ω * lin J (fun z ω => H ω * e ω * a z ω) Δ ω)) +
        ((-2) * (H ω * e ω * Z ω * ((1 + x ω) * rem (q ω, x ω))) +
          (2 * r ω ^ 2 + (2 * (H ω * Z ω * Z ω * rem (q ω, x ω) ^ 2) +
            4 * η * (H ω * Z ω * Z ω * Real.exp (x ω - q ω / 2) ^ 2))))) with hU
  have i12 := hA.fun_add (k1.1.const_mul 2)
  have i123 := i12.fun_add k2.1
  have i45 := (j6.const_mul 2).fun_add (j7.const_mul 2)
  have i89 := (k4.1.const_mul 2).fun_add (k5.1.const_mul (4 * η))
  have i789 := (hr.integrable_sq.const_mul 2).fun_add i89
  have i6789 := (k3.1.const_mul (-2)).fun_add i789
  have iU : Integrable U P := i123.fun_add (i45.fun_add i6789)
  have hpt : ∀ ω, H ω * ((D₁ ω - Z ω * Real.exp (x ω - q ω / 2)) ^ 2 +
        4 * η * (Z ω * Real.exp (x ω - q ω / 2)) ^ 2) ≤ U ω := by
    intro ω
    simp only [hU, hlin]
    have e1 : H ω * (D₁ ω - Z ω * Real.exp (x ω - q ω / 2)) ^ 2 =
        H ω * (e ω * (1 + x ω) + r ω - Z ω * rem (q ω, x ω)) ^ 2 := by
      by_cases h0 : H ω = 0
      · simp [h0]
      · rw [hD1 ω h0]
        simp only [rem, he]
        ring
    rw [mul_add, e1]
    have h3 := hH0 ω
    have h4 := hH1 ω
    nlinarith [mul_nonneg h3 (sq_nonneg (r ω + Z ω * rem (q ω, x ω))),
      mul_nonneg (sub_nonneg.2 h4) (sq_nonneg (r ω))]
  have hη0 : ∀ ω : Ω, 0 ≤ η := fun ω => (quad_nonneg J a v ω).trans (hq ω)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) iU (ae_of_all _ hpt)).trans ?_
  · have := hη0 ω
    exact mul_nonneg (hH0 ω) (by positivity)
  have qm : Measurable[m] q := measurable_quad ha
  have bq : ∀ {f g : Ω → ℝ}, Integrable f P → Measurable g → ∀ C, (∀ ω, |g ω| ≤ C) →
      Integrable (fun ω => f ω * g ω) P := fun {f g} hf hg C hC =>
    hf.mul_bdd (c := C) hg.aestronglyMeasurable (ae_of_all _ hC)
  have qm' : Measurable q := qm.mono h.le le_rfl
  have q0 : ∀ ω, 0 ≤ q ω := fun ω => quad_nonneg J a v ω
  have l2 : Integrable (fun ω => H ω * e ω * e ω * q ω) P := bq hA qm' η fun ω => by
    rw [abs_of_nonneg (q0 ω)]; exact hq ω
  have l5 : Integrable (fun ω => H ω * Z ω * Z ω * Real.exp (q ω)) P :=
    bq hC (Real.measurable_exp.comp qm') (Real.exp η) fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (hq ω)
  have l4 : Integrable (fun ω => H ω * Z ω * Z ω * (Real.exp (q ω) - 1 - q ω)) P := by
    have := (l5.sub' hC).sub' (bq hC qm' η fun ω => by rw [abs_of_nonneg (q0 ω)]; exact hq ω)
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only
    ring
  have hUi : ∫ ω, U ω ∂P = ∫ ω, ((H ω * e ω * e ω + H ω * e ω * e ω * q ω) +
      (2 * (H ω * Z ω * Z ω * (Real.exp (q ω) - 1 - q ω)) +
        4 * η * (H ω * Z ω * Z ω * Real.exp (q ω)))) ∂P + 2 * ∫ ω, r ω ^ 2 ∂P := by
    rw [integral_add (hA.fun_add l2) ((l4.const_mul 2).fun_add (l5.const_mul (4 * η))),
      integral_add hA l2, integral_add (l4.const_mul 2) (l5.const_mul (4 * η)), integral_const_mul,
      integral_const_mul]
    simp only [hU]
    rw [integral_add i123 (i45.fun_add i6789), integral_add i12 k2.1,
      integral_add hA (k1.1.const_mul 2), integral_add i45 i6789,
      integral_add (j6.const_mul 2) (j7.const_mul 2), integral_add (k3.1.const_mul (-2)) i789,
      integral_add (hr.integrable_sq.const_mul 2) i89,
      integral_add (k4.1.const_mul 2) (k5.1.const_mul (4 * η))]
    simp only [integral_const_mul]
    rw [k1.2, k2.2, k3.2, k4.2, k5.2, k6, k7]
    ring
  rw [hUi]
  refine add_le_add ?_ le_rfl
  refine integral_mono ((hA.fun_add l2).fun_add
    ((l4.const_mul 2).fun_add (l5.const_mul (4 * η)))) hwi fun ω => ?_
  have := potential_scalar (q0 ω) (hq ω) hη (hH0 ω) (hHw ω) (sq_nonneg (e ω)) (sq_nonneg (Z ω))
  refine le_trans (le_of_eq ?_) this
  simp only
  ring

end Hedge

end ConditionalDriftTestPower
