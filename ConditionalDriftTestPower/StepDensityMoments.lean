/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.StepDensityStep
public import Mathlib.Probability.Moments.ComplexMGF

/-!
# Moments of one Gaussian step
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace StepDensity

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

theorem gauss_cexp (v : ℝ≥0) :
    ∫ x : ℝ, Complex.exp (Complex.I * x) ∂gaussianReal 0 v = Real.exp (-(v : ℝ) / 2) := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := v) Complex.I
  simp only [complexMGF, id, Complex.I_sq] at h
  rw [h]
  push_cast
  congr 1
  ring

theorem gauss_id_cexp (v : ℝ≥0) :
    ∫ x : ℝ, (x : ℂ) * Complex.exp (Complex.I * x) ∂gaussianReal 0 v =
      Complex.I * (v * Real.exp (-(v : ℝ) / 2) : ℝ) := by
  have h1 := hasDerivAt_complexMGF (X := id) (μ := gaussianReal 0 v) (z := Complex.I) (by simp)
  have h0 : complexMGF id (gaussianReal 0 v) = fun z => Complex.exp (z * (0 : ℝ) + v * z ^ 2 / 2) :=
    funext fun z => complexMGF_id_gaussianReal z
  rw [h0] at h1
  have h3 : HasDerivAt (fun z : ℂ => z * ((0 : ℝ) : ℂ) + v * z ^ 2 / 2) (v * Complex.I) Complex.I := by
    have h4 := (((hasDerivAt_pow 2 Complex.I).const_mul (v : ℂ)).div_const 2)
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · push_cast
      ring
    · simp
  have := h1.unique h3.cexp
  simp only [id] at this
  rw [this]
  push_cast
  simp only [Complex.I_sq]
  rw [show Complex.I * 0 + (v : ℂ) * -1 / 2 = -v / 2 by ring]
  ring

theorem gauss_integrable_cexp (v : ℝ≥0) :
    Integrable (fun x : ℝ => Complex.exp (Complex.I * x)) (gaussianReal 0 v) := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem gauss_integrable_id_cexp (v : ℝ≥0) :
    Integrable (fun x : ℝ => (x : ℂ) * Complex.exp (Complex.I * x)) (gaussianReal 0 v) := by
  refine (gauss_integrable_pow v 1).norm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  simp

theorem cexp_re (x : ℝ) : (Complex.exp (Complex.I * x)).re = Real.cos x := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

theorem cexp_im (x : ℝ) : (Complex.exp (Complex.I * x)).im = Real.sin x := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]

theorem gauss_cos (v : ℝ≥0) :
    ∫ x, Real.cos x ∂gaussianReal 0 v = Real.exp (-(v : ℝ) / 2) := by
  have h := congrArg Complex.re (gauss_cexp v)
  rw [← RCLike.re_eq_complex_re, ← integral_re (gauss_integrable_cexp v)] at h
  simpa only [RCLike.re_eq_complex_re, cexp_re, Complex.ofReal_re] using h

theorem gauss_sin (v : ℝ≥0) : ∫ x, Real.sin x ∂gaussianReal 0 v = 0 := by
  have h := congrArg Complex.im (gauss_cexp v)
  rw [← RCLike.im_eq_complex_im, ← integral_im (gauss_integrable_cexp v)] at h
  simpa only [RCLike.im_eq_complex_im, cexp_im, Complex.ofReal_im] using h

theorem gauss_id_sin (v : ℝ≥0) :
    ∫ x, x * Real.sin x ∂gaussianReal 0 v = v * Real.exp (-(v : ℝ) / 2) := by
  have h := congrArg Complex.im (gauss_id_cexp v)
  rw [← RCLike.im_eq_complex_im, ← integral_im (gauss_integrable_id_cexp v)] at h
  simpa only [RCLike.im_eq_complex_im, Complex.im_ofReal_mul, cexp_im, Complex.I_mul_im,
    Complex.ofReal_re] using h

variable {Ω ι : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {J : Finset ι} {Δ : ι → Ω → ℝ} {v : ι → ℝ≥0}

/-- The majorant `1 + x² + exp (2x)`. -/
noncomputable def maj (x : ℝ) : ℝ := 1 + x ^ 2 + Real.exp (2 * x)

theorem maj_integrable (v : ℝ≥0) : Integrable maj (gaussianReal 0 v) :=
  ((integrable_const _).fun_add (gauss_integrable_pow v 2)).fun_add (integrable_exp_mul_gaussianReal 2)

theorem maj_integral (v : ℝ≥0) : ∫ x, maj x ∂gaussianReal 0 v = 1 + v + Real.exp (2 * v) := by
  unfold maj
  rw [integral_add ((integrable_const _).fun_add (gauss_integrable_pow v 2))
    (integrable_exp_mul_gaussianReal 2), integral_add (integrable_const _)
    (gauss_integrable_pow v 2), gauss_sq, gauss_exp]
  simp
  ring

theorem exp_le_maj (x : ℝ) : Real.exp x ≤ maj x := by
  have h : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  unfold maj
  rw [h]
  nlinarith [sq_nonneg (Real.exp x - 1), sq_nonneg x, Real.exp_pos x]

theorem abs_le_maj (x : ℝ) : |x| ≤ maj x := by
  unfold maj
  have := Real.exp_pos (2 * x)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]

theorem one_le_maj (x : ℝ) : 1 ≤ maj x := by
  unfold maj
  have := Real.exp_pos (2 * x)
  nlinarith [sq_nonneg x]

theorem sq_le_maj (x : ℝ) : x ^ 2 ≤ maj x := by
  unfold maj
  have := Real.exp_pos (2 * x)
  linarith

theorem exp_sq_le_maj (x : ℝ) : Real.exp x ^ 2 ≤ maj x := by
  have h : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  unfold maj
  rw [h]
  nlinarith [sq_nonneg x]

/-- Integrate out one step with conditional variance at most `B`, when `|φ (q, x)| ≤ K maj x` for
`0 ≤ q ≤ B`. -/
theorem IsStep.integral_maj (h : IsStep m P J Δ v) {a : ι → Ω → ℝ}
    (ha : ∀ z, Measurable[m] (a z)) {B : ℝ} (hB : ∀ ω, quad J a v ω ≤ B)
    {H : Ω → ℝ} (hH : Measurable[m] H) (hi : Integrable H P)
    {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) {K : ℝ}
    (hK : ∀ q x : ℝ, 0 ≤ q → q ≤ B → |φ (q, x)| ≤ K * maj x) {ψ : ℝ → ℝ}
    (hψ : ∀ q : ℝ≥0, ∫ x, φ (q, x) ∂gaussianReal 0 q = ψ q) :
    Integrable (fun ω => H ω * φ (quad J a v ω, lin J a Δ ω)) P ∧
      ∫ ω, H ω * φ (quad J a v ω, lin J a Δ ω) ∂P = ∫ ω, H ω * ψ (quad J a v ω) ∂P := by
  have hint : ∀ ω, Integrable (fun x => φ (quad J a v ω, x))
      (gaussianReal 0 (quad J a v ω).toNNReal) := fun ω =>
    ((maj_integrable _).const_mul K).mono' (hφ.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x => hK _ x (quad_nonneg J a v ω) (hB ω))
  have hK0 : 0 ≤ K ∨ ∀ ω : Ω, False := by
    by_cases hne : Nonempty Ω
    · obtain ⟨ω⟩ := hne
      left
      have := (abs_nonneg _).trans (hK _ 0 (quad_nonneg J a v ω) (hB ω))
      exact nonneg_of_mul_nonneg_left this (zero_lt_one.trans_le (one_le_maj 0))
    · exact Or.inr fun ω => hne ⟨ω⟩
  have hbd : ∀ ω, ∫ x, |φ (quad J a v ω, x)| ∂gaussianReal 0 (quad J a v ω).toNNReal ≤
      K * (1 + B + Real.exp (2 * B)) := by
    intro ω
    have hK0 : 0 ≤ K := hK0.resolve_right fun h => h ω
    refine (integral_mono (hint ω).abs ((maj_integrable _).const_mul K)
      fun x => hK _ x (quad_nonneg J a v ω) (hB ω)).trans ?_
    rw [integral_const_mul, maj_integral, Real.coe_toNNReal _ (quad_nonneg J a v ω)]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    have := Real.exp_le_exp.2 (by linarith [hB ω] : 2 * quad J a v ω ≤ 2 * B)
    linarith [hB ω]
  obtain ⟨h1, h2⟩ := h.integral_mul ha hH hi hφ hint hbd
  refine ⟨h1, h2.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))⟩
  have := hψ (quad J a v ω).toNNReal
  rw [Real.coe_toNNReal _ (quad_nonneg J a v ω)] at this
  simp only [this]

section Bounded

variable {a : ι → Ω → ℝ} {B : ℝ} {H : Ω → ℝ}

theorem IsStep.mean (h : IsStep m P J Δ v) (ha : ∀ z, Measurable[m] (a z))
    (hB : ∀ ω, quad J a v ω ≤ B) (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * lin J a Δ ω) P ∧ ∫ ω, H ω * lin J a Δ ω ∂P = 0 := by
  have := h.integral_maj ha hB hH hi (φ := fun p => p.2) (by fun_prop) (K := 1) (ψ := fun _ => 0)
    (fun q x _ _ => by simpa using abs_le_maj x) (fun q => by simp)
  simpa using this

theorem IsStep.second (h : IsStep m P J Δ v) (ha : ∀ z, Measurable[m] (a z))
    (hB : ∀ ω, quad J a v ω ≤ B) (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * lin J a Δ ω ^ 2) P ∧
      ∫ ω, H ω * lin J a Δ ω ^ 2 ∂P = ∫ ω, H ω * quad J a v ω ∂P :=
  h.integral_maj ha hB hH hi (φ := fun p => p.2 ^ 2) (by fun_prop) (K := 1) (ψ := fun q => q)
    (fun q x _ _ => by simpa using sq_le_maj x) (fun q => gauss_sq q)

theorem exp_sub_le {q x : ℝ} (hq : 0 ≤ q) : Real.exp (x - q / 2) ≤ Real.exp x :=
  Real.exp_le_exp.2 (by linarith)

theorem integral_exp_sub (q : ℝ≥0) : ∫ x, Real.exp (x - q / 2) ∂gaussianReal 0 q = 1 := by
  have := gauss_exp 1 q
  simp only [one_mul] at this
  simp only [Real.exp_sub, integral_div, this]
  simp

theorem integrable_exp_sub (q : ℝ≥0) :
    Integrable (fun x : ℝ => Real.exp (x - q / 2)) (gaussianReal 0 q) := by
  have := integrable_exp_mul_gaussianReal (μ := 0) (v := q) 1
  simp only [one_mul] at this
  simpa only [Real.exp_sub] using this.div_const _

theorem integral_id_exp_sub (q : ℝ≥0) : ∫ x, x * Real.exp (x - q / 2) ∂gaussianReal 0 q = q := by
  simp only [Real.exp_sub, ← mul_div_assoc, integral_div, gauss_id_exp]
  field_simp

theorem integrable_id_exp_sub (q : ℝ≥0) :
    Integrable (fun x : ℝ => x * Real.exp (x - q / 2)) (gaussianReal 0 q) := by
  simpa only [Real.exp_sub, ← mul_div_assoc] using (gauss_integrable_id_exp q).div_const _

theorem integral_exp_sub_sq (q : ℝ≥0) :
    ∫ x, Real.exp (x - q / 2) ^ 2 ∂gaussianReal 0 q = Real.exp q := by
  have h : ∀ x : ℝ, Real.exp (x - q / 2) ^ 2 = Real.exp (2 * x) / Real.exp q := fun x => by
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  simp only [h, integral_div, gauss_exp]
  rw [← Real.exp_sub]
  congr 1
  ring

theorem integrable_exp_sub_sq (q : ℝ≥0) :
    Integrable (fun x : ℝ => Real.exp (x - q / 2) ^ 2) (gaussianReal 0 q) := by
  have h : ∀ x : ℝ, Real.exp (x - q / 2) ^ 2 = Real.exp (2 * x) / Real.exp q := fun x => by
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  simp only [h]
  exact (integrable_exp_mul_gaussianReal 2).div_const _

theorem IsStep.dens (h : IsStep m P J Δ v) (ha : ∀ z, Measurable[m] (a z))
    (hB : ∀ ω, quad J a v ω ≤ B) (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * Real.exp (lin J a Δ ω - quad J a v ω / 2)) P ∧
      ∫ ω, H ω * Real.exp (lin J a Δ ω - quad J a v ω / 2) ∂P = ∫ ω, H ω ∂P := by
  have := h.integral_maj ha hB hH hi (φ := fun p => Real.exp (p.2 - p.1 / 2)) (by fun_prop) (K := 1)
    (ψ := fun _ => 1) (fun q x hq _ => by
      simpa [abs_of_pos (Real.exp_pos _)] using (exp_sub_le hq).trans (exp_le_maj x))
    (fun q => integral_exp_sub q)
  simpa using this

theorem IsStep.dens_sq (h : IsStep m P J Δ v) (ha : ∀ z, Measurable[m] (a z))
    (hB : ∀ ω, quad J a v ω ≤ B) (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * Real.exp (lin J a Δ ω - quad J a v ω / 2) ^ 2) P ∧
      ∫ ω, H ω * Real.exp (lin J a Δ ω - quad J a v ω / 2) ^ 2 ∂P =
        ∫ ω, H ω * Real.exp (quad J a v ω) ∂P :=
  h.integral_maj ha hB hH hi (φ := fun p => Real.exp (p.2 - p.1 / 2) ^ 2) (by fun_prop) (K := 1)
    (ψ := fun q => Real.exp q) (fun q x hq _ => by
      rw [abs_of_nonneg (by positivity), one_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le (exp_sub_le hq) 2).trans (exp_sq_le_maj x))
    (fun q => integral_exp_sub_sq q)

/-- The remainder of the exponential after its linear part. -/
noncomputable def rem (p : ℝ × ℝ) : ℝ := Real.exp (p.2 - p.1 / 2) - 1 - p.2

theorem measurable_rem : Measurable rem := by unfold rem; fun_prop

theorem rem_sq_le {q x : ℝ} (hq : 0 ≤ q) : rem (q, x) ^ 2 ≤ 3 * maj x := by
  have h1 : Real.exp (x - q / 2) ^ 2 ≤ Real.exp x ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (exp_sub_le hq) 2
  have h : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : 3 * maj x = 3 * (1 + x ^ 2 + Real.exp x ^ 2) := by rw [maj, h]
  rw [h2]
  simp only [rem]
  set y := Real.exp (x - q / 2)
  nlinarith [sq_nonneg (y + 1), sq_nonneg (y + x), sq_nonneg (1 - x)]

theorem IsStep.cross (h : IsStep m P J Δ v) (ha : ∀ z, Measurable[m] (a z))
    (hB : ∀ ω, quad J a v ω ≤ B) (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * ((1 + lin J a Δ ω) * rem (quad J a v ω, lin J a Δ ω))) P ∧
      ∫ ω, H ω * ((1 + lin J a Δ ω) * rem (quad J a v ω, lin J a Δ ω)) ∂P = 0 := by
  have := h.integral_maj ha hB hH hi (φ := fun p => (1 + p.2) * rem p)
    ((by fun_prop : Measurable fun p : ℝ × ℝ => 1 + p.2).mul measurable_rem) (K := 4)
    (ψ := fun _ => 0) (fun q x hq _ => by
      have h1 := rem_sq_le (x := x) hq
      have h2 : (1 + x) ^ 2 ≤ 2 * maj x := by
        unfold maj
        nlinarith [sq_nonneg (1 - x), Real.exp_pos (2 * x)]
      have h3 := one_le_maj x
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (1 + x - rem (q, x)), sq_nonneg (1 + x + rem (q, x))])
    (fun q => by
      have e : ∀ x : ℝ, (1 + x) * rem ((q : ℝ), x) =
          Real.exp (x - q / 2) + x * Real.exp (x - q / 2) - (1 + 2 * x + x ^ 2) := fun x => by
        simp only [rem]; ring
      have i1 : Integrable (fun x : ℝ => x) (gaussianReal 0 q) := by
        simpa using gauss_integrable_pow q 1
      have i2 : Integrable (fun x : ℝ => 1 + 2 * x) (gaussianReal 0 q) :=
        (integrable_const _).fun_add (i1.const_mul 2)
      simp only [e]
      rw [integral_sub ((integrable_exp_sub q).fun_add (integrable_id_exp_sub q))
        (i2.fun_add (gauss_integrable_pow q 2)), integral_add (integrable_exp_sub q)
        (integrable_id_exp_sub q), integral_add i2 (gauss_integrable_pow q 2),
        integral_add (integrable_const _) (i1.const_mul 2), integral_const_mul,
        integral_exp_sub, integral_id_exp_sub, gauss_sq]
      simp)
  simpa using this

theorem IsStep.rem_sq (h : IsStep m P J Δ v) (ha : ∀ z, Measurable[m] (a z))
    (hB : ∀ ω, quad J a v ω ≤ B) (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * rem (quad J a v ω, lin J a Δ ω) ^ 2) P ∧
      ∫ ω, H ω * rem (quad J a v ω, lin J a Δ ω) ^ 2 ∂P =
        ∫ ω, H ω * (Real.exp (quad J a v ω) - 1 - quad J a v ω) ∂P :=
  h.integral_maj ha hB hH hi (φ := fun p => rem p ^ 2) (measurable_rem.pow_const 2) (K := 3)
    (ψ := fun q => Real.exp q - 1 - q) (fun q x hq _ => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact rem_sq_le hq)
    (fun q => by
      have e : ∀ x : ℝ, rem ((q : ℝ), x) ^ 2 = Real.exp (x - q / 2) ^ 2 -
          (2 * Real.exp (x - q / 2) + 2 * (x * Real.exp (x - q / 2))) + (1 + 2 * x + x ^ 2) :=
        fun x => by simp only [rem]; ring
      have i1 : Integrable (fun x : ℝ => x) (gaussianReal 0 q) := by
        simpa using gauss_integrable_pow q 1
      have i2 : Integrable (fun x : ℝ => 1 + 2 * x) (gaussianReal 0 q) :=
        (integrable_const _).fun_add (i1.const_mul 2)
      have i3 := (integrable_exp_sub q).const_mul 2
      have i4 := (integrable_id_exp_sub q).const_mul 2
      simp only [e]
      rw [integral_add ((integrable_exp_sub_sq q).sub' (i3.fun_add i4)) (i2.fun_add (gauss_integrable_pow q 2)),
        integral_sub (integrable_exp_sub_sq q) (i3.fun_add i4), integral_add i3 i4,
        integral_add i2 (gauss_integrable_pow q 2),
        integral_add (integrable_const _) (i1.const_mul 2), integral_const_mul, integral_const_mul,
        integral_const_mul, integral_exp_sub, integral_id_exp_sub, gauss_sq, integral_exp_sub_sq]
      simp
      ring)

/-- The remainder of the normalized cosine after its constant. -/
noncomputable def cosRem (p : ℝ × ℝ) : ℝ := Real.cos p.2 * Real.exp (p.1 / 2) - 1

/-- The remainder of the normalized sine after its linear part. -/
noncomputable def sinRem (p : ℝ × ℝ) : ℝ := Real.sin p.2 * Real.exp (p.1 / 2) - p.2

theorem measurable_cosRem : Measurable cosRem := by unfold cosRem; fun_prop

theorem measurable_sinRem : Measurable sinRem := by unfold sinRem; fun_prop

theorem cosRem_abs_le {q x : ℝ} (hqB : q ≤ B) :
    |cosRem (q, x)| ≤ (Real.exp (B / 2) + 1) * maj x := by
  have h1 : Real.exp (q / 2) ≤ Real.exp (B / 2) := Real.exp_le_exp.2 (by linarith)
  have h2 : |cosRem (q, x)| ≤ Real.exp (B / 2) + 1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_one]
    have := mul_le_mul (Real.abs_cos_le_one x) h1 (Real.exp_pos _).le zero_le_one
    simp only at this ⊢
    linarith
  exact h2.trans (le_mul_of_one_le_right (by positivity) (one_le_maj x))

theorem sinRem_abs_le {q x : ℝ} (hqB : q ≤ B) :
    |sinRem (q, x)| ≤ (Real.exp (B / 2) + 1) * maj x := by
  have h1 : Real.exp (q / 2) ≤ Real.exp (B / 2) := Real.exp_le_exp.2 (by linarith)
  have h2 : |sinRem (q, x)| ≤ Real.exp (B / 2) + |x| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have := mul_le_mul (Real.abs_sin_le_one x) h1 (Real.exp_pos _).le zero_le_one
    simp only at this ⊢
    linarith
  have h3 := abs_le_maj x
  have h4 := le_mul_of_one_le_right (Real.exp_pos (B / 2)).le (one_le_maj x)
  linarith

theorem IsStep.cosRem_mean (h : IsStep m P J Δ v) (ha : ∀ z, Measurable[m] (a z))
    (hB : ∀ ω, quad J a v ω ≤ B) (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * cosRem (quad J a v ω, lin J a Δ ω)) P ∧
      ∫ ω, H ω * cosRem (quad J a v ω, lin J a Δ ω) ∂P = 0 := by
  have := h.integral_maj ha hB hH hi (φ := cosRem) measurable_cosRem (ψ := fun _ => 0)
    (fun q x _ hq => cosRem_abs_le hq) (fun q => by
      have i : Integrable Real.cos (gaussianReal 0 q) :=
        Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ Real.abs_cos_le_one)
      simp only [cosRem]
      rw [integral_sub (i.mul_const _) (integrable_const _), integral_mul_const, gauss_cos,
        ← Real.exp_add]
      simp [neg_div])
  simpa using this

theorem IsStep.sinRem_mean (h : IsStep m P J Δ v) (ha : ∀ z, Measurable[m] (a z))
    (hB : ∀ ω, quad J a v ω ≤ B) (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * sinRem (quad J a v ω, lin J a Δ ω)) P ∧
      ∫ ω, H ω * sinRem (quad J a v ω, lin J a Δ ω) ∂P = 0 := by
  have := h.integral_maj ha hB hH hi (φ := sinRem) measurable_sinRem (ψ := fun _ => 0)
    (fun q x _ hq => sinRem_abs_le hq) (fun q => by
      have i : Integrable Real.sin (gaussianReal 0 q) :=
        Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ Real.abs_sin_le_one)
      have i1 : Integrable (fun x : ℝ => x) (gaussianReal 0 q) := by
        simpa using gauss_integrable_pow q 1
      simp only [sinRem]
      rw [integral_sub (i.mul_const _) i1, integral_mul_const, gauss_sin]
      simp)
  simpa using this

theorem IsStep.trig_sq (h : IsStep m P J Δ v) (ha : ∀ z, Measurable[m] (a z))
    (hB : ∀ ω, quad J a v ω ≤ B) (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * (cosRem (quad J a v ω, lin J a Δ ω) ^ 2 +
        sinRem (quad J a v ω, lin J a Δ ω) ^ 2)) P ∧
      ∫ ω, H ω * (cosRem (quad J a v ω, lin J a Δ ω) ^ 2 +
        sinRem (quad J a v ω, lin J a Δ ω) ^ 2) ∂P =
        ∫ ω, H ω * (Real.exp (quad J a v ω) - 1 - quad J a v ω) ∂P := by
  have e : ∀ q x : ℝ, cosRem (q, x) ^ 2 + sinRem (q, x) ^ 2 = Real.exp q + 1 + x ^ 2 -
      (2 * Real.exp (q / 2) * Real.cos x + 2 * Real.exp (q / 2) * (x * Real.sin x)) := by
    intro q x
    have h1 : Real.exp (q / 2) ^ 2 = Real.exp q := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp only [cosRem, sinRem]
    linear_combination Real.exp (q / 2) ^ 2 * Real.sin_sq_add_cos_sq x + h1
  refine h.integral_maj ha hB hH hi (φ := fun p => cosRem p ^ 2 + sinRem p ^ 2)
    ((measurable_cosRem.pow_const 2).add (measurable_sinRem.pow_const 2))
    (K := 4 * Real.exp B + 4) (ψ := fun q => Real.exp q - 1 - q) (fun q x hq hqB => ?_) (fun q => ?_)
  · rw [abs_of_nonneg (by positivity)]
    have h1 : cosRem (q, x) ^ 2 + sinRem (q, x) ^ 2 ≤ 4 * Real.exp q + 2 + 2 * x ^ 2 := by
      rw [e]
      have h1 : Real.exp (q / 2) ^ 2 = Real.exp q := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hc := Real.sin_sq_add_cos_sq x
      nlinarith [sq_nonneg (Real.exp (q / 2) + Real.cos x),
        sq_nonneg (Real.exp (q / 2) * Real.sin x + x), Real.exp_pos (q / 2),
        sq_nonneg (Real.exp (q / 2) * Real.cos x), sq_nonneg (Real.sin x)]
    have h2 : Real.exp q ≤ Real.exp B := Real.exp_le_exp.2 hqB
    have h3 := one_le_maj x
    have h4 := sq_le_maj x
    have h5 := Real.exp_pos B
    nlinarith
  · have i1 : Integrable Real.cos (gaussianReal 0 q) :=
      Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ Real.abs_cos_le_one)
    have i2 : Integrable (fun x : ℝ => x * Real.sin x) (gaussianReal 0 q) := by
      refine (gauss_integrable_pow q 1).norm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [norm_mul, pow_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one x)
    have i3 := (integrable_const (Real.exp q + 1) (μ := gaussianReal 0 q)).fun_add
      (gauss_integrable_pow q 2)
    simp only [e]
    rw [integral_sub i3 ((i1.const_mul _).fun_add (i2.const_mul _)),
      integral_add (integrable_const _) (gauss_integrable_pow q 2),
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      gauss_cos, gauss_id_sin, gauss_sq]
    have h1 : Real.exp ((q : ℝ) / 2) * Real.exp (-(q : ℝ) / 2) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    simp only [integral_const, probReal_univ, one_smul]
    linear_combination (-2 - 2 * (q : ℝ)) * h1

end Bounded

end StepDensity

end ConditionalDriftTestPower
