/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.StepDensitySeq

/-!
# Cosines as sums over Gaussian steps

A cosine of a linear combination of the steps plus a phase is a constant plus a sum of steps with
bounded coefficients from the past, up to an error. The mean square of the error is at most
`∑ (exp q_k - 1 - q_k)`, where `q_k` is the variance of step `k` of the combination. This is small
when the largest `q_k` is small and their sum stays bounded.
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory ProbabilityTheory Filter Topology StepDensity
open scoped ENNReal NNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {J : Finset ι} {F : ℕ → MeasurableSpace Ω} {Δ : ℕ → ι → Ω → ℝ} {v : ℕ → ι → ℝ≥0}

/-- The conditional variance of a step with constant coefficients. -/
def cquad (J : Finset ι) (θ : ℕ → ι → ℝ) (v : ℕ → ι → ℝ≥0) (k : ℕ) : ℝ := ∑ z ∈ J, θ k z ^ 2 * v k z

/-- Half the sum of the first conditional variances. -/
noncomputable def half (J : Finset ι) (θ : ℕ → ι → ℝ) (v : ℕ → ι → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, cquad J θ v k / 2

/-- The phase after `n` steps. -/
def phase (J : Finset ι) (θ : ℕ → ι → ℝ) (Δ : ℕ → ι → Ω → ℝ) (φ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, lin J (fun z _ => θ k z) (Δ k) ω + φ

theorem cquad_nonneg (θ : ℕ → ι → ℝ) (k : ℕ) : 0 ≤ cquad J θ v k :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem half_mono (θ : ℕ → ι → ℝ) : Monotone (half J θ v) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [half, half, Finset.sum_range_succ]
  linarith [cquad_nonneg (J := J) (v := v) θ n]

theorem phase_succ (θ : ℕ → ι → ℝ) (φ : ℝ) (n : ℕ) (ω : Ω) : phase J θ Δ φ (n + 1) ω =
    phase J θ Δ φ n ω + lin J (fun z _ => θ n z) (Δ n) ω := by
  rw [phase, phase, Finset.sum_range_succ]
  ring

omit [IsProbabilityMeasure P] in
theorem measurable_phase (h : IsNoise F P J Δ v) (θ : ℕ → ι → ℝ) (φ : ℝ) (n : ℕ) :
    Measurable[F n] (phase J θ Δ φ n) := by
  induction n with
  | zero =>
    have : phase J θ Δ φ 0 = fun _ => φ := funext fun ω => by simp [phase]
    rw [this]
    exact measurable_const
  | succ n ih =>
    have : phase J θ Δ φ (n + 1) = fun ω =>
        phase J θ Δ φ n ω + lin J (fun z _ => θ n z) (Δ n) ω := funext (phase_succ θ φ n)
    rw [this]
    exact (ih.mono (h.mono n.le_succ) le_rfl).add (h.lin_adapted fun z => measurable_const)

/-- The error after `n` steps. -/
noncomputable def err (J : Finset ι) (θ : ℕ → ι → ℝ) (Δ : ℕ → ι → Ω → ℝ) (v : ℕ → ι → ℝ≥0) (φ : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  Real.cos (phase J θ Δ φ n ω) * Real.exp (half J θ v n) - Real.cos φ +
    ∑ k ∈ Finset.range n, lin J (fun z ω => Real.sin (phase J θ Δ φ k ω) * Real.exp (half J θ v k) *
      θ k z) (Δ k) ω

theorem lin_mul (c : Ω → ℝ) (t : ι → ℝ) (Δ : ι → Ω → ℝ) (ω : Ω) :
    lin J (fun z ω => c ω * t z) Δ ω = c ω * lin J (fun z _ => t z) Δ ω := by
  simp only [lin, Finset.mul_sum, mul_assoc]

theorem err_succ (θ : ℕ → ι → ℝ) (φ : ℝ) (n : ℕ) (ω : Ω) : err J θ Δ v φ (n + 1) ω =
    err J θ Δ v φ n ω +
      ((Real.cos (phase J θ Δ φ n ω) * Real.exp (half J θ v n)) *
          cosRem (cquad J θ v n, lin J (fun z _ => θ n z) (Δ n) ω) -
        (Real.sin (phase J θ Δ φ n ω) * Real.exp (half J θ v n)) *
          sinRem (cquad J θ v n, lin J (fun z _ => θ n z) (Δ n) ω)) := by
  have h1 : half J θ v (n + 1) = half J θ v n + cquad J θ v n / 2 := by
    rw [half, half, Finset.sum_range_succ]
  rw [err, err, Finset.sum_range_succ, phase_succ, h1, Real.exp_add, Real.cos_add, lin_mul]
  simp only [cosRem, sinRem]
  ring

theorem memLp_of_bdd {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) : MemLp f 2 P :=
  MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

theorem abs_cos_exp_le (x y : ℝ) : |Real.cos x * Real.exp y| ≤ Real.exp y := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one x)

theorem abs_sin_exp_le (x y : ℝ) : |Real.sin x * Real.exp y| ≤ Real.exp y := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one x)

omit [IsProbabilityMeasure P] in
theorem measurable_coef (h : IsNoise F P J Δ v) (θ : ℕ → ι → ℝ) (φ : ℝ) (k : ℕ) (z : ι) :
    Measurable[F k] fun ω => Real.sin (phase J θ Δ φ k ω) * Real.exp (half J θ v k) * θ k z :=
  ((Real.measurable_sin.comp (measurable_phase h θ φ k)).mul_const _).mul_const _

theorem abs_coef_le (θ : ℕ → ι → ℝ) (φ : ℝ) (k : ℕ) (z : ι) (ω : Ω) :
    |Real.sin (phase J θ Δ φ k ω) * Real.exp (half J θ v k) * θ k z| ≤
      Real.exp (half J θ v k) * |θ k z| := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_sin_exp_le _ _) (abs_nonneg _)

omit [IsProbabilityMeasure P] in
theorem measurable_err (h : IsNoise F P J Δ v) (θ : ℕ → ι → ℝ) (φ : ℝ) (n : ℕ) :
    Measurable[F n] (err J θ Δ v φ n) := by
  unfold err
  refine (((Real.measurable_cos.comp (measurable_phase h θ φ n)).mul_const _).sub_const _).add ?_
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  exact (h.lin_adapted (measurable_coef h θ φ k)).mono (h.mono (Finset.mem_range.1 hk)) le_rfl

theorem memLp_err (h : IsNoise F P J Δ v) (θ : ℕ → ι → ℝ) (φ : ℝ) (n : ℕ) :
    MemLp (err J θ Δ v φ n) 2 P := by
  unfold err
  refine MemLp.add (MemLp.sub ?_ (memLp_const _)) (memLp_finsetSum _ fun k _ => ?_)
  · refine memLp_of_bdd (((Real.measurable_cos.comp (measurable_phase h θ φ n)).mul_const _).mono
      (h.step n).le le_rfl) (C := Real.exp (half J θ v n)) fun ω => abs_cos_exp_le _ _
  · refine (h.step k).memLp_lin (measurable_coef h θ φ k) fun z => ?_
    exact memLp_of_bdd ((measurable_coef h θ φ k z).mono (h.step k).le le_rfl)
      (abs_coef_le θ φ k z)

theorem err_sq_succ (h : IsNoise F P J Δ v) (θ : ℕ → ι → ℝ) (φ : ℝ) (n : ℕ) :
    ∫ ω, err J θ Δ v φ (n + 1) ω ^ 2 ∂P ≤ ∫ ω, err J θ Δ v φ n ω ^ 2 ∂P +
      Real.exp (2 * half J θ v n) * (Real.exp (cquad J θ v n) - 1 - cquad J θ v n) := by
  set E := Real.exp (half J θ v n) with hE
  set q := cquad J θ v n with hq
  let c : Ω → ℝ := fun ω => Real.cos (phase J θ Δ φ n ω) * E
  let s : Ω → ℝ := fun ω => Real.sin (phase J θ Δ φ n ω) * E
  let x : Ω → ℝ := lin J (fun z _ => θ n z) (Δ n)
  have hcm : Measurable[F n] c := (Real.measurable_cos.comp (measurable_phase h θ φ n)).mul_const _
  have hsm : Measurable[F n] s := (Real.measurable_sin.comp (measurable_phase h θ φ n)).mul_const _
  have hem := measurable_err h θ φ n
  have hcL : MemLp c 2 P := memLp_of_bdd (hcm.mono (h.step n).le le_rfl) fun ω => abs_cos_exp_le _ _
  have hsL : MemLp s 2 P := memLp_of_bdd (hsm.mono (h.step n).le le_rfl) fun ω => abs_sin_exp_le _ _
  have heL := memLp_err h θ φ n
  have hB : ∀ ω : Ω, quad J (fun z _ => θ n z) (v n) ω ≤ q := fun ω => le_rfl
  have hθm : ∀ z, Measurable[F n] fun _ : Ω => θ n z := fun z => measurable_const
  have h1 := (h.step n).cosRem_mean hθm hB (H := fun ω => err J θ Δ v φ n ω * c ω) (hem.mul hcm)
    (heL.integrable_mul hcL)
  have h2 := (h.step n).sinRem_mean hθm hB (H := fun ω => err J θ Δ v φ n ω * s ω) (hem.mul hsm)
    (heL.integrable_mul hsL)
  have h3 := (h.step n).trig_sq hθm hB (H := fun _ => E ^ 2) measurable_const
    (integrable_const _)
  change Integrable (fun ω => (err J θ Δ v φ n ω * c ω) * cosRem (q, x ω)) P ∧
    ∫ ω, (err J θ Δ v φ n ω * c ω) * cosRem (q, x ω) ∂P = 0 at h1
  change Integrable (fun ω => (err J θ Δ v φ n ω * s ω) * sinRem (q, x ω)) P ∧
    ∫ ω, (err J θ Δ v φ n ω * s ω) * sinRem (q, x ω) ∂P = 0 at h2
  change Integrable (fun ω => E ^ 2 * (cosRem (q, x ω) ^ 2 + sinRem (q, x ω) ^ 2)) P ∧
    ∫ ω, E ^ 2 * (cosRem (q, x ω) ^ 2 + sinRem (q, x ω) ^ 2) ∂P =
      ∫ _, E ^ 2 * (Real.exp q - 1 - q) ∂P at h3
  have hE2 : Real.exp (2 * half J θ v n) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]; norm_num
  have hpt : ∀ ω, err J θ Δ v φ (n + 1) ω ^ 2 ≤ err J θ Δ v φ n ω ^ 2 +
      (2 * ((err J θ Δ v φ n ω * c ω) * cosRem (q, x ω)) -
        2 * ((err J θ Δ v φ n ω * s ω) * sinRem (q, x ω))) +
      E ^ 2 * (cosRem (q, x ω) ^ 2 + sinRem (q, x ω) ^ 2) := by
    intro ω
    rw [err_succ]
    have hcs : c ω ^ 2 + s ω ^ 2 = E ^ 2 := by
      simp only [c, s]
      linear_combination E ^ 2 * Real.sin_sq_add_cos_sq (phase J θ Δ φ n ω)
    change (err J θ Δ v φ n ω + (c ω * cosRem (q, x ω) - s ω * sinRem (q, x ω))) ^ 2 ≤ _
    rw [← hcs]
    nlinarith [sq_nonneg (c ω * sinRem (q, x ω) + s ω * cosRem (q, x ω))]
  have i1 := heL.integrable_sq
  have i2 := (h1.1.const_mul 2).sub' (h2.1.const_mul 2)
  refine (integral_mono (memLp_err h θ φ (n + 1)).integrable_sq ((i1.fun_add i2).fun_add h3.1)
    hpt).trans ?_
  rw [integral_add (i1.fun_add i2) h3.1, integral_add i1 i2, integral_sub (h1.1.const_mul 2)
    (h2.1.const_mul 2), integral_const_mul, integral_const_mul, h1.2, h2.2, h3.2, hE2]
  simp

theorem err_sq_le (h : IsNoise F P J Δ v) (θ : ℕ → ι → ℝ) (φ : ℝ) (n : ℕ) :
    ∫ ω, err J θ Δ v φ n ω ^ 2 ∂P ≤ Real.exp (2 * half J θ v n) *
      ∑ k ∈ Finset.range n, (Real.exp (cquad J θ v k) - 1 - cquad J θ v k) := by
  have hnn : ∀ k, 0 ≤ Real.exp (cquad J θ v k) - 1 - cquad J θ v k := fun k => by
    linarith [Real.add_one_le_exp (cquad J θ v k)]
  have key : ∀ N, ∀ n ≤ N, ∫ ω, err J θ Δ v φ n ω ^ 2 ∂P ≤ Real.exp (2 * half J θ v N) *
      ∑ k ∈ Finset.range n, (Real.exp (cquad J θ v k) - 1 - cquad J θ v k) := by
    intro N n hn
    induction n with
    | zero => simp [err, phase, half]
    | succ n ih =>
      refine (err_sq_succ h θ φ n).trans ?_
      rw [Finset.sum_range_succ, mul_add]
      have h1 : Real.exp (2 * half J θ v n) ≤ Real.exp (2 * half J θ v N) :=
        Real.exp_le_exp.2 (by linarith [half_mono (J := J) (v := v) θ (Nat.le_of_succ_le hn)])
      exact add_le_add (ih (Nat.le_of_succ_le hn)) (mul_le_mul_of_nonneg_right h1 (hnn n))
  exact key n n le_rfl

/-- The cosine of a linear combination of the steps is close to a constant plus a sum over the steps
with bounded coefficients from the past. -/
theorem cos_rep (h : IsNoise F P J Δ v) (θ : ℕ → ι → ℝ) (φ : ℝ) (n : ℕ) :
    ∃ (c : ℝ) (β : ℕ → ι → Ω → ℝ), (∀ k z, Measurable[F k] (β k z)) ∧
      (∀ k z, ∃ C : ℝ, ∀ ω, |β k z ω| ≤ C) ∧ (∀ k z, θ k z = 0 → ∀ ω, β k z ω = 0) ∧
      ∫ ω, (Real.cos (∑ k ∈ Finset.range n, lin J (fun z _ => θ k z) (Δ k) ω + φ) -
        (c + ∑ k ∈ Finset.range n, lin J (β k) (Δ k) ω)) ^ 2 ∂P ≤
          ∑ k ∈ Finset.range n, (Real.exp (cquad J θ v k) - 1 - cquad J θ v k) := by
  set E := Real.exp (-half J θ v n) with hE
  refine ⟨E * Real.cos φ, fun k z ω => -E *
    (Real.sin (phase J θ Δ φ k ω) * Real.exp (half J θ v k) * θ k z),
    fun k z => (measurable_coef h θ φ k z).const_mul _, fun k z =>
      ⟨|-E| * (Real.exp (half J θ v k) * |θ k z|), fun ω => ?_⟩,
    fun k z hz ω => by simp [hz], ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_coef_le θ φ k z ω) (abs_nonneg _)
  have h1 : E * Real.exp (half J θ v n) = 1 := by rw [hE, ← Real.exp_add]; simp
  have e : ∀ ω, Real.cos (∑ k ∈ Finset.range n, lin J (fun z _ => θ k z) (Δ k) ω + φ) -
        (E * Real.cos φ + ∑ k ∈ Finset.range n, lin J (fun z ω => -E *
          (Real.sin (phase J θ Δ φ k ω) * Real.exp (half J θ v k) * θ k z)) (Δ k) ω) =
      E * err J θ Δ v φ n ω := by
    intro ω
    have h2 : ∀ k, lin J (fun z ω => -E *
        (Real.sin (phase J θ Δ φ k ω) * Real.exp (half J θ v k) * θ k z)) (Δ k) ω =
        -E * lin J (fun z ω => Real.sin (phase J θ Δ φ k ω) * Real.exp (half J θ v k) * θ k z)
          (Δ k) ω := fun k => by
      simp only [lin, Finset.mul_sum, mul_assoc]
    simp only [h2, ← Finset.mul_sum]
    rw [err]
    change Real.cos (phase J θ Δ φ n ω) - _ = _
    linear_combination (-Real.cos (phase J θ Δ φ n ω)) * h1
  simp only [e, mul_pow, integral_const_mul]
  have h3 : E ^ 2 * Real.exp (2 * half J θ v n) = 1 := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
    simp
  calc E ^ 2 * ∫ ω, err J θ Δ v φ n ω ^ 2 ∂P
      ≤ E ^ 2 * (Real.exp (2 * half J θ v n) *
        ∑ k ∈ Finset.range n, (Real.exp (cquad J θ v k) - 1 - cquad J θ v k)) :=
        mul_le_mul_of_nonneg_left (err_sq_le h θ φ n) (sq_nonneg _)
    _ = _ := by rw [← mul_assoc, h3, one_mul]

end Hedge

end ConditionalDriftTestPower
