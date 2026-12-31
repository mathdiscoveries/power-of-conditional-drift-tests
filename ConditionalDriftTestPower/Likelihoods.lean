/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Likelihood
public import ConditionalDriftTestPower.Blocks
public import ConditionalDriftTestPower.Densities
public import ConditionalDriftTestPower.Kernels

/-!
# The likelihoods of the alternatives and of simple null laws
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {lam : ℝ≥0∞}
variable {l : Filter ℕ} {m n : ℕ → ℕ} {R : ℕ → Set ℝ} {νs : ∀ i, Measure (R i)}
  [∀ i, IsProbabilityMeasure (νs i)] {ρ : ℝ} {g : ∀ i, Score → R i → ℝ} {ct : ℕ → ℝ}

theorem abs_inc_le {R : Set ℝ} {m n : ℕ} {B : ℕ → Record R m n → R → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ω r, |B t ω r| ≤ C) (t : ℕ) (ω : Record R m n) : |inc B t ω| ≤ C := by
  unfold inc
  split_ifs with h
  · rw [abs_mul, abs_sign, one_mul]; exact hb _ _ _
  · simpa using hC

theorem fine_log_inc {R : Set ℝ} {m n : ℕ} {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B)
    (hb : ∀ t ω r, |B t ω r| ≤ 1 / 2) (t : ℕ) : Fine fun ω => Real.log (1 + inc B t ω) := by
  have h := hB.fine_inc t (g := fun ω : Record R m n => ω) measurable_id
  refine ⟨(h.1.const_add 1).log, 1, fun ω => ?_⟩
  have h1 := abs_le.1 (abs_inc_le (by norm_num) hb t ω)
  refine abs_le.2 ⟨?_, ?_⟩
  · have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + inc B t ω by linarith)
    have h2 : (1 + inc B t ω)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  · have := Real.log_le_sub_one_of_pos (show 0 < 1 + inc B t ω by linarith)
    linarith

/-- The logarithm of a product of kernels, when the sum of the increments and the sum of the
conditional variances have limits. -/
theorem small_log_kernel {B : ∀ i, ℕ → Record (R i) (m i) (n i) → R i → ℝ}
    (hB : ∀ i, Predictable (B i)) (hb : ∀ᶠ i in l, ∀ t ω r, |B i t ω r| ≤ 1 / 2) 
    (h4 : Tendsto (fun i => fourth (νs i) (B i)) l (𝓝 0))
    {L V : ∀ i, Record (R i) (m i) (n i) → ℝ}
    (hL : Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i), inc (B i) t ω) - L i ω)
    (hV : Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i), avg (νs i) fun r => B i t ω r ^ 2) -
      V i ω) :
    Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i), Real.log (1 + inc (B i) t ω)) -
      (L i ω - V i ω / 2) := by
  have h5 : Tendsto (fun i => √(fourth (νs i) (B i)) + 2 * fourth (νs i) (B i)) l (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).comp h4).add (h4.const_mul 2)
    simpa using this
  have h6 : Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i), Real.log (1 + inc (B i) t ω)) -
      ((∑ t ∈ Finset.range (n i), inc (B i) t ω) -
        (∑ t ∈ Finset.range (n i), avg (νs i) fun r => B i t ω r ^ 2) / 2) :=
    ⟨hb.mono fun i hi => by
        have hBi := hB i
        have f1 := fun t => fine_log_inc hBi hi t
        exact of_shape,
      squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun ω => abs_nonneg _)
      (hb.mono fun i hi => integral_log_prod_le (νs i) (hB i) hi) h5⟩
  refine ((h6.add hL).sub (hV.const_mul (1 / 2))).congr fun i ω => ?_
  ring

/-- The step density `1 + s B_t(r)` relative to a fair pair. -/
noncomputable def signStep {R : Set ℝ} {m n : ℕ} (B : ℕ → Record R m n → R → ℝ) (t : ℕ)
    (ω : Record R m n) (a : ℤˣ × R) : ℝ := 1 + ((a.1 : ℤ) : ℝ) * B t ω a.2

theorem isStep_signStep {R : Set ℝ} {m n : ℕ} (ν : Measure R) [IsProbabilityMeasure ν]
    {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B) (hb : ∀ t ω r, |B t ω r| ≤ 1 / 2) :
    IsStep ν (signStep B) where
  past t a := (hB.past t a.2).comp fun x => 1 + ((a.1 : ℤ) : ℝ) * x
  fine t := by unfold signStep; exact of_shape
  nonneg t ω a := by
    have : |((a.1 : ℤ) : ℝ) * B t ω a.2| ≤ 1 / 2 := by
      rw [abs_mul, abs_sign, one_mul]; exact hb _ _ _
    show 0 ≤ 1 + _
    linarith [(abs_le.1 this).1]
  one t ω := by
    unfold signStep
    rw [integral_stepLaw ν of_shape]
    have e : ∀ x : ℝ, (1 + x + (1 + -x)) / 2 = 1 := fun x => by ring
    simp [e]

theorem stepAt_signStep {R : Set ℝ} {m n : ℕ} (B : ℕ → Record R m n → R → ℝ) (t : ℕ)
    (ω : Record R m n) : stepAt (signStep B) t ω = 1 + inc B t ω := by
  unfold stepAt inc signStep
  split_ifs <;> simp

theorem stepLik_eq_exp {R : Set ℝ} {m n : ℕ} {B : ℕ → Record R m n → R → ℝ}
    (hb : ∀ t ω r, |B t ω r| ≤ 1 / 2) (ω : Record R m n) :
    stepLik (signStep B) n ω = Real.exp (∑ t ∈ Finset.range n, Real.log (1 + inc B t ω)) := by
  rw [Real.exp_sum, stepLik]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [stepAt_signStep]
  refine (Real.exp_log ?_).symm
  linarith [(abs_le.1 (abs_inc_le (by norm_num) hb t ω)).1]

/-! ### The likelihoods of the alternatives -/

theorem likStep_bounds {R : Set ℝ} {m n : ℕ} {τ : ℝ≥0} (hh : 0 < pairClock m n)
    (hτ : (τ : ℝ) ≤ √(pairClock m n)) (hθ : noiseMean m n τ < 1) (ω : Record R m n) (t : ℕ) :
    |likStep (noiseMean m n τ) ω t| ≤ τ * |score ω t| ∧
      |likStep (noiseMean m n τ) ω t - τ * score ω t| ≤
        √(pairClock m n) * τ ^ 2 * |score ω t| ^ 3 := by
  set q := √(pairClock m n) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hh
  set θ := noiseMean m n τ with hθ'
  have h0 : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ2 : θ ^ 2 = τ / q := by
    rw [hθ', noiseMean, Real.sq_sqrt (by positivity), min_eq_left hτ]
  have hT : (wordSum (lineSign ω) m t : ℝ) = q * score ω t := by
    rw [score, mul_div_cancel₀ _ hq0.ne']
  have e2 : θ ^ 2 * |(wordSum (lineSign ω) m t : ℝ)| = τ * |score ω t| := by
    rw [hθ2, hT, abs_mul, abs_of_pos hq0]; field_simp
  constructor
  · rw [likStep, abs_mul, abs_of_nonneg h0, ← e2]
    calc _ ≤ θ * (θ * |(wordSum (lineSign ω) m t : ℝ)|) :=
          mul_le_mul_of_nonneg_left (abs_ratio_le h0 hθ _) h0
      _ = _ := by ring
  · have e3 : likStep θ ω t - τ * score ω t =
        θ * (ratio θ (wordSum (lineSign ω) m t) - θ * (wordSum (lineSign ω) m t)) := by
      have : (τ : ℝ) * score ω t = θ ^ 2 * (wordSum (lineSign ω) m t) := by
        rw [hθ2, hT]; field_simp
      rw [this, likStep]; ring
    rw [e3, abs_mul, abs_of_nonneg h0]
    calc _ ≤ θ * (θ ^ 3 * |(wordSum (lineSign ω) m t : ℝ)| ^ 3) :=
          mul_le_mul_of_nonneg_left (abs_ratio_sub_le h0 hθ _) h0
      _ = (θ ^ 2) ^ 2 * |(wordSum (lineSign ω) m t : ℝ)| ^ 3 := by ring
      _ = _ := by
        rw [hθ2, hT, abs_mul, abs_of_pos hq0]; field_simp

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_likStep {R : Set ℝ} {m n : ℕ} (θ : ℝ) (t : ℕ) {A : Type*} [MeasurableSpace A]
    {k : A → Record R m n} (hk : Measurable k) : Fine fun a => likStep θ (k a) t :=
  fine_lineSign (fun s => θ * ratio θ (wordSum s m t)) hk

theorem tendsto_noiseMean (h : ClockRegime l m n lam) {τs : ℕ → ℝ≥0} {τ : ℝ≥0}
    (hτ : Tendsto τs l (𝓝 τ)) : Tendsto (fun i => noiseMean (m i) (n i) (τs i)) l (𝓝 0) := by
  have hq : Tendsto (fun i => √(pairClock (m i) (n i))) l atTop :=
    Real.tendsto_sqrt_atTop.comp h.clock
  have hτ' : Tendsto (fun i => (τs i : ℝ)) l (𝓝 τ) := NNReal.tendsto_coe.2 hτ
  have h1 : Tendsto (fun i => (τs i : ℝ) / √(pairClock (m i) (n i))) l (𝓝 0) := hτ'.div_atTop hq
  have h2 : Tendsto (fun i => min (τs i : ℝ) √(pairClock (m i) (n i)) / √(pairClock (m i) (n i))) l
      (𝓝 0) := squeeze_zero (fun i => by positivity)
    (fun i => div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)) h1
  have := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at this
  exact this

/-- **The likelihoods of the alternatives.** For strengths `τ_i → τ` the likelihood of the
alternative follows `L_τ = exp(τ G - τ² / 2)`. -/
theorem MagRegime.follows_alternative (S : GaussianPaths.{u})
    (h : MagRegime l m n νs lam ρ g ct) {τs : ℕ → ℝ≥0} {τ : ℝ≥0}
    (hτ : Tendsto τs l (𝓝 τ)) :
    Follows l m n νs g S ρ (fun i => mixLik (noiseMean (m i) (n i) (τs i)))
      fun x : Elem lam → ℝ => τ * x none - (τ : ℝ) ^ 2 / 2 := by
  have hτ' : Tendsto (fun i => (τs i : ℝ)) l (𝓝 τ) := NNReal.tendsto_coe.2 hτ
  have hq : Tendsto (fun i => √(pairClock (m i) (n i))) l atTop :=
    Real.tendsto_sqrt_atTop.comp h.clock
  have hc := h.toClockRegime
  have hθ := tendsto_noiseMean hc hτ
  have heq : (fun ω => Real.exp ((τ : ℝ) * gaussEval (lam := lam) S ρ ω none - (τ : ℝ) ^ 2 / 2)) =
      S.altDensity lam ρ τ := rfl
  set B : ∀ i, ℕ → Record (R i) (m i) (n i) → R i → ℝ :=
    fun i t ω _ => likStep (noiseMean (m i) (n i) (τs i)) ω t with hB
  have hBp : ∀ i, Predictable (B i) := fun i =>
    ⟨fun t _ => pastDep_likStep _ t, fun t => fine_likStep _ t measurable_fst⟩
  have hev : ∀ᶠ i in l, 0 < pairClock (m i) (n i) ∧ (τs i : ℝ) ≤ √(pairClock (m i) (n i)) ∧
      noiseMean (m i) (n i) (τs i) ≤ 1 / 2 ∧ (τs i : ℝ) ≤ τ + 1 := by
    filter_upwards [h.clock.eventually_gt_atTop 0, hq.eventually_ge_atTop ((τ : ℝ) + 1),
      hθ.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
      hτ'.eventually_lt_const (lt_add_one (τ : ℝ))] with i h1 h2 h3 h4
    exact ⟨h1, h4.le.trans h2, h3.le, h4.le⟩
  have hb : ∀ᶠ i in l, ∀ t ω r, |B i t ω r| ≤ 1 / 2 := hev.mono fun i hi t ω r => by
    have h0 : 0 ≤ noiseMean (m i) (n i) (τs i) := Real.sqrt_nonneg _
    simp only [hB, likStep]
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right h0 (abs_ratio_le_one h0 (by linarith [hi.2.2.1]) _)).trans hi.2.2.1
  have hbd : ∀ᶠ i in l, ∀ t (ω : Record (R i) (m i) (n i)),
      |likStep (noiseMean (m i) (n i) (τs i)) ω t| ≤ τs i * |score ω t| ∧
      |likStep (noiseMean (m i) (n i) (τs i)) ω t - τs i * score ω t| ≤
        √(pairClock (m i) (n i)) * (τs i : ℝ) ^ 2 * |score ω t| ^ 3 := hev.mono fun i hi t ω =>
    likStep_bounds hi.1 hi.2.1 (by linarith [hi.2.2.1]) ω t
  -- the product of the two bounds
  have hprod : ∀ᶠ i in l, ∀ t (ω : Record (R i) (m i) (n i)),
      |likStep (noiseMean (m i) (n i) (τs i)) ω t - τs i * score ω t| * (2 * (τs i * |score ω t|)) ≤
        2 * ((τ : ℝ) + 1) ^ 3 * (√(pairClock (m i) (n i)) * score ω t ^ 4) := by
    filter_upwards [hbd, hev] with i hi hi' t ω
    have h1 : (0 : ℝ) ≤ τs i := (τs i).2
    calc _ ≤ √(pairClock (m i) (n i)) * (τs i : ℝ) ^ 2 * |score ω t| ^ 3 *
          (2 * (τs i * |score ω t|)) := mul_le_mul_of_nonneg_right (hi t ω).2 (by positivity)
      _ = 2 * (τs i : ℝ) ^ 3 * (√(pairClock (m i) (n i)) * |score ω t| ^ 4) := by ring
      _ ≤ _ := by
        rw [Even.pow_abs (by decide : Even 4)]
        have := pow_le_pow_left₀ h1 hi'.2.2.2 3
        gcongr
  have hlim : Tendsto (fun i => 2 * ((τ : ℝ) + 1) ^ 3 * (√(pairClock (m i) (n i)) *
      ∑ t ∈ Finset.range (n i), ∫ ω, score ω t ^ 4 ∂fairLaw (m i) (n i) (νs i))) l (𝓝 0) := by
    simpa using (tendsto_fourth hc νs).const_mul (2 * ((τ : ℝ) + 1) ^ 3)
  -- the linear part
  have hL1 : Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i), inc (B i) t ω) -
      τs i * recEval (g i) ω (none : Elem lam) := by
    refine Small.of_sq (Eventually.of_forall fun i => ?_)
      (squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun ω => sq_nonneg _) ?_ hlim)
    · have hBi := hBp i
      have fg := h.fine i
      exact of_shape
    filter_upwards [hprod, hbd] with i hi hi'
    set D : ℕ → Record (R i) (m i) (n i) → R i → ℝ := fun t ω _ =>
      likStep (noiseMean (m i) (n i) (τs i)) ω t - τs i * score ω t with hD
    have hDp : Predictable D := ⟨fun t _ => (pastDep_likStep _ t).comp₂ (pastDep_score t)
      fun x y => x - τs i * y, fun t => by simp only [hD]; exact of_shape⟩
    have e : ∀ ω, (∑ t ∈ Finset.range (n i), inc (B i) t ω) -
        τs i * recEval (g i) ω (none : Elem lam) = ∑ t ∈ Finset.range (n i), inc D t ω := fun ω => by
      rw [recEval, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold inc
      split_ifs
      · simp only [hD, hB, elemCoef, elemMag]; ring
      · simp
    simp only [e]
    rw [integral_sum_inc_sq (νs i) hDp le_rfl, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono of_shape of_shape fun ω => ?_
    show avg (νs i) (fun _ =>
      (likStep (noiseMean (m i) (n i) (τs i)) ω t - τs i * score ω t) ^ 2) ≤ _
    rw [avg_const, ← sq_abs, pow_two]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (hi t ω)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg (τs i))]
    linarith [(hi' t ω).1]
  have hL2 : Small l m n νs fun i ω => (τs i - (τ : ℝ)) * recEval (g i) ω (none : Elem lam) := by
    refine Small.of_sq (Eventually.of_forall fun i => ?_) ?_
    · have fg := h.fine i
      exact of_shape
    have h0 : Tendsto (fun i => ((τs i : ℝ) - τ) ^ 2 * 2) l (𝓝 0) := by
      have := ((hτ'.sub_const (τ : ℝ)).pow 2).mul_const 2
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun ω => sq_nonneg _) ?_ h0
    filter_upwards [eventually_sum_sq_le hc νs] with i hi
    simp only [mul_pow]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (integral_sum_inc_sq (νs i) (predictable_elem (h.fine i) none) le_rfl).le.trans ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) hi
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show avg (νs i) (fun _ => (score ω t * 1) ^ 2) = _
    rw [avg_const, mul_one]
  -- the conditional variances
  have hV1 : Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i),
      avg (νs i) fun r => B i t ω r ^ 2) - (τs i : ℝ) ^ 2 * ∑ t ∈ Finset.range (n i),
        score ω t ^ 2 := by
    refine ⟨Eventually.of_forall fun i => ?_, squeeze_zero' (Eventually.of_forall fun i =>
      integral_nonneg fun ω => abs_nonneg _) ?_ hlim⟩
    · have hBi := hBp i
      exact of_shape
    filter_upwards [hprod, hbd] with i hi hi'
    have hBi := hBp i
    have e : 2 * ((τ : ℝ) + 1) ^ 3 * (√(pairClock (m i) (n i)) *
        ∑ t ∈ Finset.range (n i), ∫ ω, score ω t ^ 4 ∂fairLaw (m i) (n i) (νs i)) =
        ∫ ω, ∑ t ∈ Finset.range (n i), 2 * ((τ : ℝ) + 1) ^ 3 *
          (√(pairClock (m i) (n i)) * score ω t ^ 4) ∂fairLaw (m i) (n i) (νs i) := by
      rw [integral_finsetSum, Finset.mul_sum, Finset.mul_sum] <;> try exact of_shape
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_const_mul, integral_const_mul]
    rw [e]
    refine integral_mono of_shape of_shape fun ω => ?_
    show |_ - _| ≤ _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    simp only [hB, avg_const]
    refine le_trans ?_ (hi t ω)
    rw [show likStep (noiseMean (m i) (n i) (τs i)) ω t ^ 2 - (τs i : ℝ) ^ 2 * score ω t ^ 2 =
      (likStep (noiseMean (m i) (n i) (τs i)) ω t - τs i * score ω t) *
        (likStep (noiseMean (m i) (n i) (τs i)) ω t + τs i * score ω t) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul (τs i : ℝ), abs_of_nonneg (NNReal.coe_nonneg (τs i))]
    linarith [(hi' t ω).1]
  have hV2 : Small l m n νs fun i ω => (τs i : ℝ) ^ 2 * (∑ t ∈ Finset.range (n i),
      score ω t ^ 2) - (τ : ℝ) ^ 2 :=
    (Small.mul_tendsto (tendsto_score_sq hc νs) (hτ'.pow 2)).congr fun i ω => by ring
  refine ⟨(IsCyl.coord none).comp (f := fun x => (τ : ℝ) * x - (τ : ℝ) ^ 2 / 2) (by fun_prop),
    heq ▸ memLp_altDensity ρ τ, heq ▸ integral_altDensity h.rho_mem' τ,
    Eventually.of_forall fun i => fine_mixLik _ measurable_id,
    Eventually.of_forall fun i => integral_mixLik (νs i) (τs i),
    fun i ω => ∑ t ∈ Finset.range (n i), Real.log (1 + inc (B i) t ω), ?_, ?_⟩
  · filter_upwards [hb, hev] with i hi hi' ω
    have h0 : 0 ≤ noiseMean (m i) (n i) (τs i) := Real.sqrt_nonneg _
    have h1 : noiseMean (m i) (n i) (τs i) < 1 := hi'.2.2.1.trans_lt (by norm_num)
    rw [← stepLik_eq_exp hi, mixLik_eq_prod h0 h1, stepLik]
    refine Finset.prod_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.1 ht
    have := lineSign_step ω ⟨t, ht'⟩
    rw [stepAt_signStep]
    simp only [inc, ht', dite_true, hB, sgn, this]
    ring
  · refine (small_log_kernel hBp hb ?_
      (L := fun i ω => τ * recEval (g i) ω (none : Elem lam)) (V := fun _ _ => (τ : ℝ) ^ 2)
      ((hL1.add hL2).congr fun i ω => by ring) ((hV1.add hV2).congr fun i ω => by ring)).congr
      fun i ω => rfl
    refine squeeze_zero' (Eventually.of_forall fun i => fourth_nonneg _ _) ?_
      (by simpa using (tendsto_fourth' hc νs).const_mul (((τ : ℝ) + 1) ^ 4))
    filter_upwards [hbd, hev] with i hi hi'
    exact fourth_le (νs i) (hBp i) fun t ω r =>
      (hi t ω).1.trans (mul_le_mul_of_nonneg_right hi'.2.2.2 (abs_nonneg _))

/-! ### The likelihoods of the null laws -/

/-- **The likelihoods of the simple null laws.** The product of the step densities given by a finite
family of disjoint blocks follows the exponential density of the family. -/
theorem MagRegime.follows_blocks (S : GaussianPaths.{u}) (h : MagRegime l m n νs lam ρ g ct)
    {J : Type*} (s : Finset J) (b : J → Block lam) (hdis : BlocksDisjoint s b)
    (h2 : MemLp (fun ω => Real.exp (blockLin s b (gaussEval S ρ ω) -
      blockEn s b (gaussEval S ρ ω) / 2)) 2 S.P)
    (h1 : ∫ ω, Real.exp (blockLin s b (gaussEval S ρ ω) - blockEn s b (gaussEval S ρ ω) / 2) ∂S.P =
      1) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ᶠ i in l, ∀ t (ω : Record (R i) (m i) (n i)) r,
        |gatedInc s b (g i) (δ / ct i) t ω r| ≤ 1 / 2) ∧
      Follows l m n νs g S ρ (fun i => stepLik (signStep (gatedInc s b (g i) (δ / ct i))) (n i))
        fun x => blockLin s b x - blockEn s b x / 2 := by
  obtain ⟨C, hC1, hC⟩ := h.cut
  have hK : 0 ≤ blockBound s b * C := mul_nonneg (blockBound_nonneg s b) (by linarith)
  set δ : ℝ := 1 / (2 * (blockBound s b * C + 1)) with hδ'
  have hδ : 0 < δ := by positivity
  have hb : ∀ᶠ i in l, ∀ t (ω : Record (R i) (m i) (n i)) r,
      |gatedInc s b (g i) (δ / ct i) t ω r| ≤ 1 / 2 := hC.mono fun i hi t ω r => by
    have hc : 0 < ct i := by linarith [hi.1]
    refine (abs_gatedInc_le' s b (C := C * ct i) (by positivity) (by positivity)
      (fun a => hi.2.2 a r) t ω).trans ?_
    have e : blockBound s b * (C * ct i) * (δ / ct i) = blockBound s b * C * δ := by field_simp
    rw [e, hδ', mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hBp : ∀ i, Predictable (m := m i) (n := n i) (gatedInc s b (g i) (δ / ct i)) :=
    fun i => predictable_gatedInc s b (h.fine i) _
  refine ⟨δ, hδ, hb, (isCyl_blockLin s b).comp₂ (isCyl_blockEn s b) (f := fun x y => x - y / 2)
    (by fun_prop), h2, h1,
    hb.mono fun i hi => (isStep_signStep (νs i) (hBp i) hi).fine_stepLik _,
    hb.mono fun i hi => (isStep_signStep (νs i) (hBp i) hi).integral_stepLik _,
    fun i ω => ∑ t ∈ Finset.range (n i), Real.log (1 + inc (gatedInc s b (g i) (δ / ct i)) t ω),
    hb.mono fun i hi ω => stepLik_eq_exp hi ω, ?_⟩
  exact small_log_kernel hBp hb (h.tendsto_fourth_inc hBp (K := blockBound s b * C)
      (hC.mono fun i hi t ω r => (abs_gatedInc_le s b (C := C * ct i) (fun a => hi.2.2 a r) _ t
        ω).trans (le_of_eq (by ring))))
    (h.small_blockLin s b (h.gateSmall hδ)) (h.small_blockEn s b hdis (h.gateSmall hδ))

end ConditionalDriftTestPower
