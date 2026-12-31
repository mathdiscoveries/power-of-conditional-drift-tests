/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Likelihood
public import ConditionalDriftTestPower.Increments
public import ConditionalDriftTestPower.RecordBasics
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Laws of the record given by step densities

A law of the record can be described by the density of each pair given the past, relative to a fair
pair. This file computes conditional expectations under such a law. The alternative is one of them.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {R : Set ℝ} {m n : ℕ}

/-! ### Functions of the past -/

/-- A measurable function that depends on the past only is measurable for the past. -/
theorem PastDep.measurable {β : Type*} [MeasurableSpace β] {t : Fin n} {f : Record R m n → β}
    (h : PastDep t f) (hf : Measurable f) : Measurable[pastSigma t] f := by
  rcases isEmpty_or_nonempty R with hR | ⟨⟨r⟩⟩
  · have : IsEmpty (Record R m n) := ⟨fun ω => hR.false (ω.2 t).2⟩
    intro s _
    have e : f ⁻¹' s = ∅ := Set.eq_empty_of_isEmpty _
    rw [e]; exact @MeasurableSet.empty _ (pastSigma t)
  · let fill : (Fin m → ℤˣ) × ({s : Fin n // s < t} → ℤˣ × R) → Record R m n :=
      fun z => (z.1, fun s => if hs : s < t then z.2 ⟨s, hs⟩ else (1, r))
    have hfill : Measurable fill := by
      refine measurable_fst.prodMk (measurable_pi_iff.2 fun s => ?_)
      by_cases hs : s < t
      · simp only [hs, dite_true]; fun_prop
      · simp only [hs, dite_false]; fun_prop
    have e : f = (f ∘ fill) ∘ history t := by
      ext ω
      refine h ω _ rfl fun s hs => ?_
      have hs' : s < t := hs
      simp [fill, history, hs']
    rw [e]
    exact (hf.comp hfill).comp (comap_measurable (history t))

theorem pastDep_indicator {t : Fin n} {A : Set (Record R m n)} (hA : MeasurableSet[pastSigma t] A) :
    PastDep t (A.indicator fun _ => (1 : ℝ)) := by
  obtain ⟨B, -, rfl⟩ := hA
  intro ω ω' h1 h2
  have e : history t ω = history t ω' := Prod.ext h1 (funext fun s => h2 s.1 s.2)
  have e' : ω ∈ history t ⁻¹' B ↔ ω' ∈ history t ⁻¹' B := by
    show history t ω ∈ B ↔ history t ω' ∈ B
    rw [e]
  by_cases h : ω ∈ history t ⁻¹' B
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e'.1 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (e'.2 h')]

/-! ### Step densities -/

/-- `D` is a step density relative to a fair pair with magnitude law `ν`: `D_t` depends on the past
and on one pair, is measurable, bounded and nonnegative, and has mean one given the past. -/
structure IsStep (ν : Measure R) (D : ℕ → Record R m n → ℤˣ × R → ℝ) : Prop where
  past : ∀ t a, PastDep t fun ω => D t ω a
  fine : ∀ t, Fine fun z : Record R m n × (ℤˣ × R) => D t z.1 z.2
  nonneg : ∀ t ω a, 0 ≤ D t ω a
  one : ∀ t ω, ∫ a, D t ω a ∂stepLaw ν = 1

@[aesop 30% apply (transparency! := default) (rule_sets := [Measurable])]
theorem IsStep.fine_app {ν : Measure R} {D : ℕ → Record R m n → ℤˣ × R → ℝ} (hD : IsStep ν D)
    (t : ℕ) {A : Type*} [MeasurableSpace A] {g : A → Record R m n} {k : A → ℤˣ × R}
    (hg : Measurable g) (hk : Measurable k) : Fine fun a => D t (g a) (k a) :=
  (hD.fine t).app (g := fun a => (g a, k a)) (hg.prodMk hk)

/-- The density of the observed pair at step `t`, and one beyond the end of the record. -/
noncomputable def stepAt (D : ℕ → Record R m n → ℤˣ × R → ℝ) (t : ℕ) (ω : Record R m n) : ℝ :=
  if h : t < n then D t ω (ω.2 ⟨t, h⟩) else 1

/-- The likelihood of the first `k` steps. -/
noncomputable def stepLik (D : ℕ → Record R m n → ℤˣ × R → ℝ) (k : ℕ) (ω : Record R m n) : ℝ :=
  ∏ t ∈ Finset.range k, stepAt D t ω

variable {ν : Measure R} [IsProbabilityMeasure ν] {D : ℕ → Record R m n → ℤˣ × R → ℝ}

omit [IsProbabilityMeasure ν] in
theorem IsStep.fine_stepAt (hD : IsStep ν D) (t : ℕ) : Fine (stepAt D t) := by
  unfold stepAt
  exact of_shape

omit [IsProbabilityMeasure ν] in
theorem IsStep.fine_stepLik (hD : IsStep ν D) (k : ℕ) : Fine (stepLik D k) :=
  Fine.prod _ fun t _ => hD.fine_stepAt t

omit [IsProbabilityMeasure ν] in
theorem IsStep.stepAt_nonneg (hD : IsStep ν D) (t : ℕ) (ω : Record R m n) : 0 ≤ stepAt D t ω := by
  unfold stepAt
  split_ifs
  · exact hD.nonneg _ _ _
  · exact zero_le_one

omit [IsProbabilityMeasure ν] in
theorem IsStep.stepLik_nonneg (hD : IsStep ν D) (k : ℕ) (ω : Record R m n) : 0 ≤ stepLik D k ω :=
  Finset.prod_nonneg fun t _ => hD.stepAt_nonneg t ω

omit [IsProbabilityMeasure ν] in
theorem IsStep.pastDep_stepLik (hD : IsStep ν D) (k : ℕ) : PastDep k (stepLik D k) := by
  refine PastDep.prod fun t ht => ?_
  have ht := Finset.mem_range.1 ht
  unfold stepAt
  split_ifs with h
  · intro ω ω' h1 h2
    show D t ω (ω.2 ⟨t, h⟩) = D t ω' (ω'.2 ⟨t, h⟩)
    rw [h2 ⟨t, h⟩ ht]
    exact hD.past t _ ω ω' h1 fun s hs => h2 s (hs.trans ht)
  · exact PastDep.const _

/-- Bounded times integrable is integrable. -/
theorem Fine.mul_integrable {A : Type*} [MeasurableSpace A] {μ : Measure A} {f g : A → ℝ}
    (hf : Fine f) (hg : Integrable g μ) : Integrable (fun a => f a * g a) μ := by
  obtain ⟨h1, C, hC⟩ := hf
  exact hg.bdd_mul h1.aestronglyMeasurable (ae_of_all _ hC)

/-- Later steps do not change means of functions of the past. -/
theorem IsStep.integral_stepLik_mul (hD : IsStep ν D) {k j : ℕ} (hkj : k ≤ j)
    {G : Record R m n → ℝ} (hG : PastDep k G) (iG : Integrable G (fairLaw m n ν)) :
    ∫ ω, stepLik D j ω * G ω ∂fairLaw m n ν = ∫ ω, stepLik D k ω * G ω ∂fairLaw m n ν := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j hkj ih =>
    rw [← ih]
    by_cases hj : j < n
    · have h := integral_step (m := m) ν ⟨j, hj⟩ (Φ := fun ω a => stepLik D j ω * G ω * D j ω a)
        (fun a => ((hD.pastDep_stepLik j).comp₂ (hG.mono hkj) fun x y => x * y).comp₂
          (hD.past j a) fun x y => x * y)
        ((((hD.fine_stepLik j).mul (hD.fine_stepAt j)).mul_integrable iG).congr
          (ae_of_all _ fun ω => by
            show stepLik D j ω * stepAt D j ω * G ω = _
            rw [stepAt, dite_eq_left hj]; ring))
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h.trans
        (integral_congr_ae (ae_of_all _ fun ω => ?_)))
      · show stepLik D (j + 1) ω * G ω = _
        rw [stepLik, Finset.prod_range_succ, stepAt, dite_eq_left hj]
        show stepLik D j ω * _ * _ = _
        ring
      · show ∫ a, stepLik D j ω * G ω * D j ω a ∂stepLaw ν = _
        rw [integral_const_mul, hD.one, mul_one]
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show stepLik D (j + 1) ω * G ω = _
      rw [stepLik, Finset.prod_range_succ, stepAt, dite_eq_right hj, mul_one]
      rfl

theorem IsStep.integral_stepLik (hD : IsStep ν D) (k : ℕ) :
    ∫ ω, stepLik D k ω ∂fairLaw m n ν = 1 := by
  have h := hD.integral_stepLik_mul (Nat.zero_le k) (PastDep.const (1 : ℝ)) (integrable_const _)
  simpa [stepLik] using h

/-- The law of the record with fair initial signs and step densities `D`. -/
noncomputable def lawOf (ν : Measure R) (D : ℕ → Record R m n → ℤˣ × R → ℝ) :
    Measure (Record R m n) :=
  (fairLaw m n ν).withDensity fun ω => ENNReal.ofReal (stepLik D n ω)

omit [IsProbabilityMeasure ν] in
theorem IsStep.integral_lawOf (hD : IsStep ν D) (φ : Record R m n → ℝ) :
    ∫ ω, φ ω ∂lawOf ν D = ∫ ω, stepLik D n ω * φ ω ∂fairLaw m n ν := by
  rw [lawOf, integral_withDensity_eq_integral_toReal_smul
    (hD.fine_stepLik n).1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show (ENNReal.ofReal _).toReal • _ = _
  rw [ENNReal.toReal_ofReal (hD.stepLik_nonneg n ω), smul_eq_mul]

omit [IsProbabilityMeasure ν] in
theorem IsStep.integrable_lawOf (hD : IsStep ν D) {φ : Record R m n → ℝ}
    (hφ : Integrable φ (fairLaw m n ν)) : Integrable φ (lawOf ν D) := by
  rw [lawOf, integrable_withDensity_iff_integrable_smul' (hD.fine_stepLik n).1.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((hD.fine_stepLik n).mul_integrable hφ).congr (ae_of_all _ fun ω => ?_)
  show _ = (ENNReal.ofReal _).toReal • _
  rw [ENNReal.toReal_ofReal (hD.stepLik_nonneg n ω), smul_eq_mul]

theorem IsStep.isProbabilityMeasure (hD : IsStep ν D) : IsProbabilityMeasure (lawOf ν D) := by
  constructor
  rw [lawOf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((hD.fine_stepLik n).integrable _)
      (ae_of_all _ fun ω => hD.stepLik_nonneg n ω), hD.integral_stepLik, ENNReal.ofReal_one]

/-- A function of the pair at time `t` that is integrable for a fair pair is integrable. -/
theorem integrable_pair (ν : Measure R) [IsProbabilityMeasure ν] {g : ℤˣ × R → ℝ}
    (hg : Integrable g (stepLaw ν)) (t : Fin n) :
    Integrable (fun ω : Record R m n => g (ω.2 t)) (fairLaw m n ν) :=
  (measurePreserving_pair ν t).integrable_comp_of_integrable hg

omit [IsProbabilityMeasure ν] in
theorem IsStep.pastDep_mean (hD : IsStep ν D) (t : ℕ) (g : ℤˣ × R → ℝ) :
    PastDep t fun ω => ∫ a, D t ω a * g a ∂stepLaw ν := fun ω ω' h1 h2 => by
  have e : ∀ a, D t ω a = D t ω' a := fun a => hD.past t a ω ω' h1 h2
  simp only [e]

theorem IsStep.integrable_prod (hD : IsStep ν D) (t : ℕ) {g : ℤˣ × R → ℝ}
    (hg : Integrable g (stepLaw ν)) :
    Integrable (fun z : Record R m n × (ℤˣ × R) => D t z.1 z.2 * g z.2)
      ((fairLaw m n ν).prod (stepLaw ν)) :=
  (hD.fine t).mul_integrable (hg.comp_snd _)

/-- **Conditional expectations under step densities.** Given the past, the mean of `g(S_t, R_t)` is
its integral against the step density. -/
theorem IsStep.condExp (hD : IsStep ν D) (t : Fin n) {g : ℤˣ × R → ℝ} (hgm : Measurable g)
    (hg : Integrable g (stepLaw ν)) :
    (lawOf ν D)[fun ω => g (ω.2 t) | pastSigma t] =ᵐ[lawOf ν D]
      fun ω => ∫ a, D t ω a * g a ∂stepLaw ν := by
  have hP := hD.isProbabilityMeasure
  have i1 := integrable_pair (m := m) ν hg t
  have i2 : Integrable (fun ω => ∫ a, D t ω a * g a ∂stepLaw ν) (fairLaw m n ν) :=
    (hD.integrable_prod t hg).integral_prod_left
  have m2 : Measurable fun ω => ∫ a, D t ω a * g a ∂stepLaw ν :=
    (((hD.fine t).1.mul (hgm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := stepLaw ν)).measurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (pastSigma_le t) (hD.integrable_lawOf i1)
    (fun A _ _ => (hD.integrable_lawOf i2).integrableOn) (fun A hA _ => ?_)
    ((hD.pastDep_mean t g).measurable m2).stronglyMeasurable.aestronglyMeasurable
  have hA' : MeasurableSet A := pastSigma_le t A hA
  set H : Record R m n → ℝ := A.indicator fun _ => 1 with hH
  have hHp : PastDep t H := pastDep_indicator hA
  have fH : Fine H := fine_indicator hA'
  have e : ∀ f : Record R m n → ℝ, ∫ ω in A, f ω ∂lawOf ν D =
      ∫ ω, stepLik D n ω * (H ω * f ω) ∂fairLaw m n ν := fun f => by
    rw [← integral_indicator hA', hD.integral_lawOf]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ * _ = _ * _
    by_cases h : ω ∈ A <;> simp [hH, h]
  rw [e, e, hD.integral_stepLik_mul t.2.le
    (hHp.comp₂ (hD.pastDep_mean t g) fun x y => x * y) (fH.mul_integrable i2),
    hD.integral_stepLik_mul (Nat.succ_le_of_lt t.2) (G := fun ω => H ω * g (ω.2 t))
      ((hHp.mono (Nat.le_succ _)).comp₂ ((pastDep_step t (Nat.lt_succ_self _)).comp g)
        fun x y => x * y) (fH.mul_integrable i1)]
  have h := integral_step (m := m) ν t
    (Φ := fun ω a => stepLik D t ω * H ω * (D t ω a * g a))
    (fun a => ((hD.pastDep_stepLik t).comp₂ hHp fun x y => x * y).comp₂
      ((hD.past t a).comp fun x => x * g a) fun x y => x * y)
    ((((((hD.fine_stepLik t).mul fH).mul (hD.fine_stepAt t))).mul_integrable i1).congr
      (ae_of_all _ fun ω => by
        show stepLik D t ω * H ω * stepAt D t ω * g (ω.2 t) = _
        rw [stepAt, dite_eq_left t.2]; ring))
  refine Eq.trans (Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) h.symm)
    (integral_congr_ae (ae_of_all _ fun ω => ?_))
  · show _ = ∫ a, stepLik D t ω * H ω * (D t ω a * g a) ∂stepLaw ν
    rw [integral_const_mul]; ring
  · show _ = stepLik D (t + 1) ω * _
    rw [stepLik, Finset.prod_range_succ, stepAt, dite_eq_left t.2]
    show _ = stepLik D t ω * _ * _
    ring

/-! ### Null laws -/

/-- The price change as a function of one pair. -/
def pairPrice (a : ℤˣ × R) : ℝ := ((a.1 : ℤ) : ℝ) * (a.2 : ℝ)

theorem measurable_pairPrice : Measurable (pairPrice : ℤˣ × R → ℝ) :=
  ((fine_sign measurable_fst).1).mul (measurable_subtype_coe.comp measurable_snd)

theorem pairPrice_sq (a : ℤˣ × R) : pairPrice a ^ 2 = (a.2 : ℝ) ^ 2 := by
  rw [pairPrice, mul_pow, ← sq_abs ((a.1 : ℤ) : ℝ), abs_sign]; ring

theorem integrable_pairPrice_sq (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν) :
    Integrable (fun a : ℤˣ × R => pairPrice a ^ 2) (stepLaw ν) := by
  simp only [pairPrice_sq]
  exact h2.comp_snd _

theorem integrable_pairPrice (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν) :
    Integrable (pairPrice : ℤˣ × R → ℝ) (stepLaw ν) :=
  ((memLp_two_iff_integrable_sq measurable_pairPrice.aestronglyMeasurable).2
    (integrable_pairPrice_sq h2)).integrable one_le_two

/-- The price moments under a law given by step densities. -/
theorem IsStep.price_moments (hD : IsStep ν D) (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν)
    (t : Fin n) : Integrable (fun ω => priceChange t ω ^ 2) (lawOf ν D) ∧
      (lawOf ν D)[priceChange t | pastSigma t] =ᵐ[lawOf ν D]
        (fun ω => ∫ a, D t ω a * pairPrice a ∂stepLaw ν) ∧
      (lawOf ν D)[fun ω => priceChange t ω ^ 2 | pastSigma t] =ᵐ[lawOf ν D]
        fun ω => ∫ a, D t ω a * pairPrice a ^ 2 ∂stepLaw ν := by
  have i2 := integrable_pairPrice_sq (ν := ν) h2
  have i1 := integrable_pairPrice (ν := ν) h2
  have m1 := measurable_pairPrice (R := R)
  have a1 := hD.integrable_lawOf (integrable_pair (m := m) ν i2 t)
  have a2 := hD.condExp t m1 i1
  have a3 := hD.condExp t (m1.pow_const 2) i2
  exact ⟨a1, a2, a3⟩

/-- Step densities with a small conditional price drift give null laws. -/
theorem IsStep.isNullLaw (hD : IsStep ν D) (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν) {ζ : ℝ}
    (h : ∀ (t : Fin n) ω, |∫ a, D t ω a * pairPrice a ∂stepLaw ν| ≤
      driftCap ζ m n * √(∫ a, D t ω a * pairPrice a ^ 2 ∂stepLaw ν)) :
    IsNullLaw ζ (lawOf ν D) := by
  refine ⟨hD.isProbabilityMeasure, fun t => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hD.price_moments h2 t
  refine ⟨a1, ?_⟩
  filter_upwards [a2, a3] with ω b2 b3
  rw [b2, b3]
  exact h t ω

/-- Step densities without conditional price drift give martingale laws. -/
theorem IsStep.isMartingaleLaw (hD : IsStep ν D) (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν)
    (h : ∀ (t : Fin n) ω, ∫ a, D t ω a * pairPrice a ∂stepLaw ν = 0) :
    IsMartingaleLaw (lawOf ν D) := by
  refine ⟨hD.isProbabilityMeasure, fun t => ?_⟩
  obtain ⟨a1, a2, -⟩ := hD.price_moments h2 t
  refine ⟨a1, ?_⟩
  filter_upwards [a2] with ω b2
  rw [b2]
  exact h t ω

/-! ### The alternative as a law with step densities -/

theorem noiseMean_mem_Icc (m n : ℕ) (τ : ℝ≥0) : noiseMean m n τ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, (noiseMean_mem m n τ).2⟩

/-- The step density `1 + d_t s` of the alternative. -/
noncomputable def altStep (θ : ℝ) (t : ℕ) (ω : Record R m n) (a : ℤˣ × R) : ℝ :=
  1 + drift θ t ω * ((a.1 : ℤ) : ℝ)

theorem one_add_mul_sign_nonneg {d : ℝ} (h : |d| ≤ 1) (s : ℤˣ) : 0 ≤ 1 + d * ((s : ℤ) : ℝ) := by
  have : |d * ((s : ℤ) : ℝ)| ≤ 1 := by rw [abs_mul, abs_sign, mul_one]; exact h
  linarith [(abs_le.1 this).1]

theorem isStep_altStep (ν : Measure R) [IsProbabilityMeasure ν] {θ : ℝ}
    (h : θ ∈ Set.Icc (0 : ℝ) 1) : IsStep ν (altStep (m := m) (n := n) θ) where
  past t a := (pastDep_drift θ t).comp fun d => 1 + d * ((a.1 : ℤ) : ℝ)
  fine t := by unfold altStep; exact of_shape
  nonneg t ω a := one_add_mul_sign_nonneg ((abs_drift_le h t ω).trans h.2) _
  one t ω := by
    unfold altStep
    rw [integral_stepLaw ν of_shape]
    have e : ∀ x : ℝ, (1 + x + (1 + -x)) / 2 = 1 := fun x => by ring
    simp [e]

theorem stepLik_altStep {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (ω : Record R m n) :
    stepLik (altStep θ) n ω = mixLik θ ω := by
  rw [mixLik_eq_prod_drift h, stepLik]
  refine Finset.prod_congr rfl fun t ht => ?_
  have ht := Finset.mem_range.1 ht
  rw [stepAt, dite_eq_left ht, altStep, sgn, ← lineSign_step ω ⟨t, ht⟩]

/-- **The alternative as a law with step densities.** -/
theorem alternativeLaw_eq_lawOf (ν : Measure R) [IsProbabilityMeasure ν] (τ : ℝ≥0) :
    alternativeLaw m n ν τ = lawOf ν (altStep (noiseMean m n τ)) := by
  have hD := isStep_altStep (m := m) (n := n) ν (noiseMean_mem_Icc m n τ)
  have hP := hD.isProbabilityMeasure
  refine Measure.ext fun s hs => ?_
  have h1 := integral_alternativeLaw (m := m) (n := n) ν τ (fine_indicator hs)
  have h2 := hD.integral_lawOf (s.indicator 1)
  simp only [stepLik_altStep (noiseMean_mem_Icc m n τ)] at h2
  rw [← h2, integral_indicator_one hs, integral_indicator_one hs] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1

/-- The conditional sign mean under the alternative is the drift. -/
theorem signDrift_ae (ν : Measure R) [IsProbabilityMeasure ν] (τ : ℝ≥0) (t : Fin n) :
    signDrift (m := m) ν τ t =ᵐ[alternativeLaw m n ν τ] fun ω => drift (noiseMean m n τ) t ω := by
  have hD := isStep_altStep (m := m) (n := n) ν (noiseMean_mem_Icc m n τ)
  have f1 : Fine fun a : ℤˣ × R => ((a.1 : ℤ) : ℝ) := of_shape
  have h := hD.condExp t f1.1 (f1.integrable _)
  rw [signDrift, alternativeLaw_eq_lawOf]
  refine h.trans (ae_of_all _ fun ω => ?_)
  show ∫ a, altStep _ t ω a * ((a.1 : ℤ) : ℝ) ∂stepLaw ν = _
  unfold altStep
  rw [integral_stepLaw ν of_shape]
  have e : ∀ x : ℝ, (1 + x + (x + -1)) / 2 = x := fun x => by ring
  simp [e]

end ConditionalDriftTestPower
