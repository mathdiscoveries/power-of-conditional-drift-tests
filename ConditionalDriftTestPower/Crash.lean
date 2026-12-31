/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Kernels
public import ConditionalDriftTestPower.Designs

/-!
# The crash law

Part (A) of the main theorem. At each step the crash law follows the alternative with probability
`1 - p_t` and otherwise moves by the magnitude `r` against the conditional drift. This makes it a
martingale law that dominates the alternative up to the factor `∏ (1 - p_t)`. The magnitude `r` may
have probability zero under `ν`, so densities are taken with respect to `(ν + δ_r) / 2`.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {R : Set ℝ} {m n : ℕ}

/-! ### A change of the magnitude law -/

/-- The law of independent magnitudes after a change of the magnitude law. -/
theorem pi_withDensity {A : Type*} [MeasurableSpace A] (μ' μ : Measure A) [IsProbabilityMeasure μ']
    [IsProbabilityMeasure μ] {k : A → ℝ} (hk : Fine k) (h0 : ∀ a, 0 ≤ k a)
    (h : ∀ s, MeasurableSet s → μ s = ENNReal.ofReal (∫ a, s.indicator k a ∂μ')) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ').withDensity (fun x => ENNReal.ofReal (∏ t, k (x t))) =
      Measure.pi fun _ : Fin n => μ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hfin : Fine fun x : Fin n → A => ∏ t, (s t).indicator k (x t) := by
    refine Fine.prod _ fun t _ => ?_
    have h1 : Fine ((s t).indicator k) := by
      refine Fine.of_abs_le (hk.1.indicator (hs t)) hk fun a => ?_
      by_cases ha : a ∈ s t <;> simp [ha]
    exact h1.app (measurable_pi_apply t)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : ∀ x : Fin n → A, (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (∏ t, k (x t))) x =
      ENNReal.ofReal (∏ t, (s t).indicator k (x t)) := fun x => by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun t _ => (Set.indicator_of_mem (hx t (Set.mem_univ t)) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨t, ht⟩ : ∃ t, x t ∉ s t := by simpa [Set.mem_univ_pi] using hx
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (Set.indicator_of_notMem ht _), ENNReal.ofReal_zero]
  rw [lintegral_congr e, ← ofReal_integral_eq_lintegral_ofReal (hfin.integrable _)
    (ae_of_all _ fun x => Finset.prod_nonneg fun t _ => Set.indicator_nonneg (fun a _ => h0 a) _),
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun t => (s t).indicator k),
    ENNReal.ofReal_prod_of_nonneg fun t _ => integral_nonneg fun a =>
      Set.indicator_nonneg (fun a _ => h0 a) _]
  exact Finset.prod_congr rfl fun t _ => (h _ (hs t)).symm

/-- The magnitude law `(ν + δ_r) / 2`. -/
noncomputable def halfLaw (ν : Measure R) (r : R) : Measure R :=
  (2 : ℝ≥0∞)⁻¹ • ν + (2 : ℝ≥0∞)⁻¹ • Measure.dirac r

instance isProbabilityMeasure_halfLaw (ν : Measure R) [IsProbabilityMeasure ν] (r : R) :
    IsProbabilityMeasure (halfLaw ν r) := by
  constructor
  simp [halfLaw, ENNReal.inv_two_add_inv_two]

theorem integrable_halfLaw {ν : Measure R} {r : R} {f : R → ℝ} (hf : Integrable f ν) :
    Integrable f (halfLaw ν r) :=
  (hf.smul_measure (by simp)).add_measure ((integrable_dirac enorm_lt_top).smul_measure (by simp))

theorem integral_halfLaw {ν : Measure R} {r : R} {f : R → ℝ} (hf : Integrable f ν) :
    ∫ x, f x ∂halfLaw ν r = (∫ x, f x ∂ν + f r) / 2 := by
  rw [halfLaw, integral_add_measure (hf.smul_measure (by simp))
    ((integrable_dirac enorm_lt_top).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac]
  simp
  ring

open Classical in
/-- The density of `ν` with respect to `(ν + δ_r) / 2`. -/
noncomputable def keepDen (ν : Measure R) (r x : R) : ℝ :=
  if x = r then 2 * ν.real {r} / (ν.real {r} + 1) else 2

open Classical in
/-- The density of `δ_r` with respect to `(ν + δ_r) / 2`. -/
noncomputable def hitDen (ν : Measure R) (r x : R) : ℝ :=
  if x = r then 2 / (ν.real {r} + 1) else 0

theorem fine_keepDen (ν : Measure R) (r : R) : Fine (keepDen ν r) :=
  Fine.ite (measurableSet_singleton r) (Fine.const _) (Fine.const _)

theorem fine_hitDen (ν : Measure R) (r : R) : Fine (hitDen ν r) :=
  Fine.ite (measurableSet_singleton r) (Fine.const _) (Fine.const _)

theorem keepDen_nonneg (ν : Measure R) (r x : R) : 0 ≤ keepDen ν r x := by
  unfold keepDen
  have : 0 ≤ ν.real {r} := measureReal_nonneg
  split_ifs <;> positivity

theorem hitDen_nonneg (ν : Measure R) (r x : R) : 0 ≤ hitDen ν r x := by
  unfold hitDen
  have : 0 ≤ ν.real {r} := measureReal_nonneg
  split_ifs <;> positivity

variable {ν : Measure R} [IsProbabilityMeasure ν]

theorem integral_ite_eq (r : R) {f : R → ℝ} (hf : Integrable f ν) (a b : ℝ) :
    (open Classical in ∫ x, (if x = r then a else b) * f x ∂ν) =
      b * ∫ x, f x ∂ν + (a - b) * (ν.real {r} * f r) := by
  classical
  have e : ∀ x, (if x = r then a else b) * f x =
      b * f x + (a - b) * ({r} : Set R).indicator (fun _ => f r) x := fun x => by
    by_cases h : x = r
    · simp [h]; ring
    · simp [h]
  have i1 : Integrable (({r} : Set R).indicator fun _ => f r) ν :=
    (integrable_const _).indicator (measurableSet_singleton r)
  simp only [e]
  rw [integral_add (hf.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator_const _ (measurableSet_singleton r), smul_eq_mul]

theorem integral_keepDen (r : R) {f : R → ℝ} (hf : Integrable f ν) :
    ∫ x, keepDen ν r x * f x ∂halfLaw ν r = ∫ x, f x ∂ν := by
  rw [integral_halfLaw ((fine_keepDen ν r).mul_integrable hf)]
  have h := integral_ite_eq r hf (2 * ν.real {r} / (ν.real {r} + 1)) 2
  have ha : 0 ≤ ν.real {r} := measureReal_nonneg
  unfold keepDen
  rw [h, ite_eq_left rfl]
  field_simp
  ring

theorem integral_hitDen (r : R) {f : R → ℝ} (hf : Integrable f ν) :
    ∫ x, hitDen ν r x * f x ∂halfLaw ν r = f r := by
  rw [integral_halfLaw ((fine_hitDen ν r).mul_integrable hf)]
  have h := integral_ite_eq r hf (2 / (ν.real {r} + 1)) 0
  have ha : 0 ≤ ν.real {r} := measureReal_nonneg
  unfold hitDen
  rw [h, ite_eq_left rfl]
  field_simp
  ring

/-- The fair law with magnitudes `ν` has the density `∏ f(R_t)` with respect to the fair law with
magnitudes `(ν + δ_r) / 2`. -/
theorem integral_fairLaw_halfLaw (r : R) (φ : Record R m n → ℝ) :
    ∫ ω, φ ω ∂fairLaw m n ν =
      ∫ ω, (∏ t : Fin n, keepDen ν r (ω.2 t).2) * φ ω ∂fairLaw m n (halfLaw ν r) := by
  have fk : Fine fun a : ℤˣ × R => keepDen ν r a.2 := (fine_keepDen ν r).app measurable_snd
  have key : (Measure.pi fun _ : Fin n => stepLaw (halfLaw ν r)).withDensity
      (fun x => ENNReal.ofReal (∏ t, keepDen ν r (x t).2)) = Measure.pi fun _ => stepLaw ν := by
    refine pi_withDensity _ _ fk (fun a => keepDen_nonneg _ _ _) (fun s hs => ?_) n
    have f1 : Fine (s.indicator (1 : ℤˣ × R → ℝ)) := fine_indicator hs
    have e : ∀ a : ℤˣ × R, s.indicator (fun a => keepDen ν r a.2) a =
        keepDen ν r a.2 * s.indicator (1 : ℤˣ × R → ℝ) a := fun a => by
      by_cases ha : a ∈ s <;> simp [ha]
    have h1 := integral_indicator_one (μ := stepLaw ν) hs
    rw [integral_stepLaw ν (f1.integrable _)] at h1
    simp only [e]
    rw [integral_stepLaw _ ((fk.mul f1).integrable _)]
    have e2 : ∀ x : R, (keepDen ν r x * s.indicator (1 : ℤˣ × R → ℝ) (1, x) +
        keepDen ν r x * s.indicator (1 : ℤˣ × R → ℝ) (-1, x)) / 2 = keepDen ν r x *
          ((s.indicator (1 : ℤˣ × R → ℝ) (1, x) + s.indicator (1 : ℤˣ × R → ℝ) (-1, x)) / 2) :=
      fun x => by ring
    simp only [e2]
    have f2 : Fine fun x : R => (s.indicator (1 : ℤˣ × R → ℝ) (1, x) +
        s.indicator (1 : ℤˣ × R → ℝ) (-1, x)) / 2 :=
      ((f1.app (g := fun x : R => ((1 : ℤˣ), x)) (by fun_prop)).add
        (f1.app (g := fun x : R => ((-1 : ℤˣ), x)) (by fun_prop))).div_const 2
    rw [integral_keepDen r (f2.integrable _), h1, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hm : Measurable fun x : Fin n → ℤˣ × R => ENNReal.ofReal (∏ t, keepDen ν r (x t).2) :=
    (Fine.prod Finset.univ fun t _ => fk.app (g := fun x : Fin n → ℤˣ × R => x t)
      (measurable_pi_apply t)).1.ennreal_ofReal
  have hm' : Measurable fun z : Record R m n => ENNReal.ofReal (∏ t, keepDen ν r (z.2 t).2) :=
    hm.comp measurable_snd
  rw [fairLaw_eq, fairLaw_eq, productLaw, productLaw, ← key, prod_withDensity_right hm,
    integral_withDensity_eq_integral_toReal_smul hm' (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show (ENNReal.ofReal _).toReal • _ = _
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun t _ => keepDen_nonneg _ _ _), smul_eq_mul]

/-! ### The crash law -/

/-- The sign of `d`, with value one at zero. -/
noncomputable def sg (d : ℝ) : ℝ := if 0 ≤ d then 1 else -1

theorem abs_sg (d : ℝ) : |sg d| = 1 := by unfold sg; split_ifs <;> simp

theorem sg_mul_abs (d : ℝ) : sg d * |d| = d := by
  unfold sg
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h)]; ring

/-- The probability of a crash: `p = c |d| / (r + c |d|)`. -/
noncomputable def crashProb (c r d : ℝ) : ℝ := c * |d| / (r + c * |d|)

theorem crashProb_mem {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (d : ℝ) :
    0 ≤ crashProb c r d ∧ crashProb c r d ≤ 1 := by
  have h : 0 ≤ c * |d| := by positivity
  exact ⟨by unfold crashProb; positivity, (div_le_one (by linarith)).2 (by linarith)⟩

/-- The step density of the crash law with respect to a fair sign and a magnitude of law
`(ν + δ_r) / 2`: with probability `1 - p` the pair follows the alternative, and with probability `p`
the magnitude is `r` and the sign opposes the drift. -/
noncomputable def crashStep (ν : Measure R) (r : R) (c θ : ℝ) (t : ℕ) (ω : Record R m n)
    (a : ℤˣ × R) : ℝ :=
  (1 - crashProb c r (drift θ t ω)) * ((1 + drift θ t ω * ((a.1 : ℤ) : ℝ)) * keepDen ν r a.2) +
    crashProb c r (drift θ t ω) * ((1 + -sg (drift θ t ω) * ((a.1 : ℤ) : ℝ)) * hitDen ν r a.2)

theorem fine_crashProb {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (θ : ℝ) (t : ℕ) :
    Fine fun ω : Record R m n => crashProb c r (drift θ t ω) := by
  have h : Measurable fun ω : Record R m n => drift θ t ω := (fine_drift θ t measurable_id).1
  refine ⟨?_, 1, fun ω => ?_⟩
  · have h1 : Measurable fun ω : Record R m n => c * |drift θ t ω| :=
      (continuous_abs.measurable.comp h).const_mul c
    exact h1.div (h1.const_add r)
  · have := crashProb_mem hc hr (drift θ t ω)
    rw [abs_of_nonneg this.1]; exact this.2

theorem fine_sg_drift (θ : ℝ) (t : ℕ) : Fine fun ω : Record R m n => sg (drift θ t ω) := by
  unfold sg
  exact Fine.ite_le (Fine.const 0) (fine_drift θ t measurable_id) (Fine.const 1) (Fine.const (-1))

theorem integral_add_four {A : Type*} [MeasurableSpace A] {μ : Measure A} {f₁ f₂ f₃ f₄ : A → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (a b c d : ℝ) :
    ∫ x, (a * f₁ x + b * f₂ x + (c * f₃ x + d * f₄ x)) ∂μ =
      a * ∫ x, f₁ x ∂μ + b * ∫ x, f₂ x ∂μ + (c * ∫ x, f₃ x ∂μ + d * ∫ x, f₄ x ∂μ) := by
  have i1 : Integrable (fun x => a * f₁ x + b * f₂ x) μ := (h₁.const_mul a).add (h₂.const_mul b)
  have i2 : Integrable (fun x => c * f₃ x + d * f₄ x) μ := (h₃.const_mul c).add (h₄.const_mul d)
  rw [integral_add i1 i2, integral_add (h₁.const_mul a) (h₂.const_mul b),
    integral_add (h₃.const_mul c) (h₄.const_mul d)]
  simp only [integral_const_mul]

/-- Averages under the crash step density. -/
theorem integral_crashStep (r : R) (c θ : ℝ) (t : ℕ) (ω : Record R m n) (g : ℤˣ × R → ℝ)
    (g1 : Integrable (fun x => g (1, x)) ν) (g2 : Integrable (fun x => g (-1, x)) ν)
    (hg : Integrable g (stepLaw (halfLaw ν r))) :
    ∫ a, crashStep ν r c θ t ω a * g a ∂stepLaw (halfLaw ν r) =
      (1 - crashProb c r (drift θ t ω)) * (((1 + drift θ t ω) * ∫ x, g (1, x) ∂ν +
        (1 - drift θ t ω) * ∫ x, g (-1, x) ∂ν) / 2) +
      crashProb c r (drift θ t ω) * (((1 - sg (drift θ t ω)) * g (1, r) +
        (1 + sg (drift θ t ω)) * g (-1, r)) / 2) := by
  set d := drift θ t ω
  set p := crashProb c r d
  have fc : Fine fun a : ℤˣ × R => crashStep ν r c θ t ω a := by
    have h1 := (fine_keepDen ν r).app (g := fun a : ℤˣ × R => a.2) measurable_snd
    have h2 := (fine_hitDen ν r).app (g := fun a : ℤˣ × R => a.2) measurable_snd
    unfold crashStep
    exact of_shape
  rw [integral_stepLaw _ (fc.mul_integrable hg)]
  have e : ∀ x : R, (crashStep ν r c θ t ω (1, x) * g (1, x) +
      crashStep ν r c θ t ω (-1, x) * g (-1, x)) / 2 =
      ((1 - p) * ((1 + d) / 2) * (keepDen ν r x * g (1, x)) +
        (1 - p) * ((1 - d) / 2) * (keepDen ν r x * g (-1, x))) +
      (p * ((1 - sg d) / 2) * (hitDen ν r x * g (1, x)) +
        p * ((1 + sg d) / 2) * (hitDen ν r x * g (-1, x))) := fun x => by
    simp only [crashStep, Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg]
    ring
  simp only [e]
  have k1 := (fine_keepDen ν r).mul_integrable (integrable_halfLaw (r := r) g1)
  have k2 := (fine_keepDen ν r).mul_integrable (integrable_halfLaw (r := r) g2)
  have k3 := (fine_hitDen ν r).mul_integrable (integrable_halfLaw (r := r) g1)
  have k4 := (fine_hitDen ν r).mul_integrable (integrable_halfLaw (r := r) g2)
  rw [integral_add_four k1 k2 k3 k4, integral_keepDen r g1, integral_keepDen r g2,
    integral_hitDen r g1, integral_hitDen r g2]
  ring

theorem isStep_crashStep (r : R) {c θ : ℝ} (hc : 0 ≤ c) (hr : 0 < (r : ℝ))
    (h : θ ∈ Set.Icc (0 : ℝ) 1) : IsStep (halfLaw ν r) (crashStep (m := m) (n := n) ν r c θ) where
  past t a := (pastDep_drift θ t).comp fun d =>
    (1 - crashProb c r d) * ((1 + d * ((a.1 : ℤ) : ℝ)) * keepDen ν r a.2) +
      crashProb c r d * ((1 + -sg d * ((a.1 : ℤ) : ℝ)) * hitDen ν r a.2)
  fine t := by
    have h1 := (fine_keepDen ν r).app (g := fun z : Record R m n × (ℤˣ × R) => z.2.2) (by fun_prop)
    have h2 := (fine_hitDen ν r).app (g := fun z : Record R m n × (ℤˣ × R) => z.2.2) (by fun_prop)
    have h3 := (fine_crashProb (R := R) (m := m) (n := n) hc hr θ t).app
      (g := fun z : Record R m n × (ℤˣ × R) => z.1) measurable_fst
    have h4 := (fine_sg_drift (R := R) (m := m) (n := n) θ t).app
      (g := fun z : Record R m n × (ℤˣ × R) => z.1) measurable_fst
    unfold crashStep
    exact of_shape
  nonneg t ω a := by
    have hp := crashProb_mem hc hr (drift θ t ω)
    refine add_nonneg (mul_nonneg (by linarith [hp.2]) (mul_nonneg ?_ (keepDen_nonneg _ _ _)))
      (mul_nonneg hp.1 (mul_nonneg ?_ (hitDen_nonneg _ _ _)))
    · exact one_add_mul_sign_nonneg ((abs_drift_le h t ω).trans h.2) _
    · exact one_add_mul_sign_nonneg (by rw [abs_neg, abs_sg]) _
  one t ω := by
    have h1 := integral_crashStep (ν := ν) r c θ t ω (fun _ => 1) (integrable_const _)
      (integrable_const _) (integrable_const _)
    simp only [mul_one] at h1
    rw [h1]
    simp

/-- The crash law is a martingale law, for `r > 0`, a noise mean in `[0, 1]` and a magnitude law with
nonnegative mean and finite second moment. -/
theorem isMartingaleLaw_crash (r : R) {θ : ℝ} (hr : 0 < (r : ℝ)) (h : θ ∈ Set.Icc (0 : ℝ) 1)
    (h2 : Integrable (fun x : R => (x : ℝ) ^ 2) ν) (h0 : 0 ≤ ∫ x : R, (x : ℝ) ∂ν) :
    IsMartingaleLaw (lawOf (halfLaw ν r) (crashStep (m := m) (n := n) ν r (∫ x, (x : ℝ) ∂ν) θ)) := by
  have h2' := integrable_halfLaw (r := r) h2
  have i1 : Integrable (fun x : R => (x : ℝ)) ν :=
    ((memLp_two_iff_integrable_sq measurable_subtype_coe.aestronglyMeasurable).2 h2).integrable
      one_le_two
  refine (isStep_crashStep (ν := ν) r h0 hr h).isMartingaleLaw h2' fun t ω => ?_
  rw [integral_crashStep (ν := ν) r _ θ t ω pairPrice (by simpa [pairPrice] using i1)
    (by simpa [pairPrice] using i1.neg) (integrable_pairPrice h2')]
  set d := drift θ t ω
  set c := ∫ x : R, (x : ℝ) ∂ν with hc
  have e1 : ∫ x : R, pairPrice ((1 : ℤˣ), x) ∂ν = c := by simp [pairPrice, hc]
  have e2 : ∫ x : R, pairPrice ((-1 : ℤˣ), x) ∂ν = -c := by
    simp [pairPrice, hc, integral_neg]
  rw [e1, e2]
  simp only [pairPrice, Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg]
  have h3 : 0 < (r : ℝ) + c * |d| := by positivity
  have h4 : (1 - crashProb c r d) * (c * |d|) = crashProb c r d * r := by
    unfold crashProb; field_simp; ring
  have h5 := sg_mul_abs d
  calc _ = (1 - crashProb c r d) * (c * d) - crashProb c r d * (sg d * r) := by ring
    _ = sg d * ((1 - crashProb c r d) * (c * |d|) - crashProb c r d * r) := by
      linear_combination (-(1 - crashProb c r d) * c) * h5
    _ = 0 := by rw [h4]; ring

theorem one_sub_prod_le {ι : Type*} (s : Finset ι) {p : ι → ℝ} (h : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    1 - ∏ i ∈ s, (1 - p i) ≤ min 1 (∑ i ∈ s, p i) := by
  classical
  refine le_min (by linarith [Finset.prod_nonneg fun i hi => sub_nonneg.2 (h i hi).2]) ?_
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 : ∏ i ∈ s, (1 - p i) ≤ 1 := Finset.prod_le_one₀
      (fun i hi => sub_nonneg.2 (h i (Finset.mem_insert_of_mem hi)).2)
      fun i hi => by linarith [(h i (Finset.mem_insert_of_mem hi)).1]
    nlinarith

/-- **The crash law is close to the alternative.** For `r > 0` and a magnitude law with nonnegative
mean, the mean of a test under the alternative exceeds its mean under the crash law by at most the
mean of `min(1, ∑ p_t)` under the alternative. -/
theorem power_le_integral_crash (h0 : 0 ≤ ∫ x : R, (x : ℝ) ∂ν)
    {r : R} (hr : 0 < (r : ℝ)) (τ : ℝ≥0) {φ : Record R m n → ℝ} (hφ : IsTest φ) :
    power ν φ τ ≤ ∫ ω, φ ω ∂lawOf (halfLaw ν r)
        (crashStep (m := m) (n := n) ν r (∫ x, (x : ℝ) ∂ν) (noiseMean m n τ)) +
      ∫ ω, min 1 (∑ t : Fin n, crashProb (∫ x, (x : ℝ) ∂ν) r
        (drift (noiseMean m n τ) t ω)) ∂alternativeLaw m n ν τ := by
  set θ := noiseMean m n τ
  set c := ∫ x : R, (x : ℝ) ∂ν
  obtain ⟨α, hα⟩ : ∃ α, α = ∫ ω, φ ω ∂lawOf (halfLaw ν r)
    (crashStep (m := m) (n := n) ν r c θ) := ⟨_, rfl⟩
  rw [← hα]
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := noiseMean_mem_Icc m n τ
  have fφ : Fine φ := ⟨hφ.1, 1, fun ω => by rw [abs_of_nonneg (hφ.2 ω).1]; exact (hφ.2 ω).2⟩
  have hD := isStep_crashStep (m := m) (n := n) (ν := ν) r h0 hr hθ
  have fp : ∀ t : ℕ, Fine fun ω : Record R m n => crashProb c r (drift θ t ω) := fun t =>
    fine_crashProb h0 hr θ t
  have hp : ∀ (t : ℕ) (ω : Record R m n), 0 ≤ crashProb c r (drift θ t ω) ∧
    crashProb c r (drift θ t ω) ≤ 1 := fun t ω => crashProb_mem h0 hr _
  have a1 := hα.ge
  rw [hD.integral_lawOf] at a1
  have fP : Fine fun ω : Record R m n => ∏ t : Fin n, (1 - crashProb c r (drift θ t ω)) :=
    Fine.prod _ fun t _ => (Fine.const 1).sub (fp t)
  have fM : Fine fun ω : Record R m n => mixLik θ ω := fine_mixLik θ measurable_id
  have a2 : ∫ ω, mixLik θ ω * ((∏ t : Fin n, (1 - crashProb c r (drift θ t ω))) * φ ω)
      ∂fairLaw m n ν ≤ α := by
    rw [integral_fairLaw_halfLaw r]
    refine le_trans (integral_mono (Fine.integrable (Fine.mul (Fine.prod _ fun t _ =>
      (fine_keepDen ν r).app (g := fun ω : Record R m n => (ω.2 t).2) (by fun_prop))
      (fM.mul (fP.mul fφ))) _) (((hD.fine_stepLik n).mul fφ).integrable _) fun ω => ?_) a1
    show _ ≤ stepLik _ n ω * φ ω
    rw [← stepLik_altStep hθ, stepLik, stepLik, Finset.prod_range, Finset.prod_range]
    calc _ = (∏ t : Fin n, (1 - crashProb c r (drift θ t ω)) *
          (stepAt (altStep θ) t ω * keepDen ν r (ω.2 t).2)) * φ ω := by
          simp only [Finset.prod_mul_distrib]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun t _ => ?_) fun t _ => ?_)
          (hφ.2 ω).1
        · exact mul_nonneg (by linarith [(hp t ω).2]) (mul_nonneg
            ((isStep_altStep ν hθ).stepAt_nonneg _ _) (keepDen_nonneg _ _ _))
        · rw [stepAt, stepAt, dite_eq_left t.2, dite_eq_left t.2]
          refine le_add_of_nonneg_right (mul_nonneg (hp t ω).1 (mul_nonneg ?_ (hitDen_nonneg _ _ _)))
          exact one_add_mul_sign_nonneg (by rw [abs_neg, abs_sg]) _
  have fA : Fine fun ω : Record R m n => min 1 (∑ t : Fin n, crashProb c r (drift θ t ω)) :=
    (Fine.const 1).min (Fine.sum _ fun t _ => fp t)
  rw [power_eq_mixLik ν fφ, integral_alternativeLaw ν τ fA]
  refine le_trans ?_ (add_le_add_left a2 _)
  rw [← integral_add ((fM.mul (fP.mul fφ)).integrable _) ((fM.mul fA).integrable _)]
  refine integral_mono ((fM.mul fφ).integrable _)
    (((fM.mul (fP.mul fφ)).add (fM.mul fA)).integrable _) fun ω => ?_
  show mixLik θ ω * φ ω ≤ mixLik θ ω * (_ * φ ω) + mixLik θ ω * _
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mixLik_nonneg hθ ω)
  have b1 := one_sub_prod_le Finset.univ (p := fun t : Fin n => crashProb c r (drift θ t ω))
    fun t _ => hp t ω
  have b2 : 0 ≤ 1 - ∏ t : Fin n, (1 - crashProb c r (drift θ t ω)) := by
    have := Finset.prod_le_one₀ (s := (Finset.univ : Finset (Fin n)))
      (f := fun t : Fin n => 1 - crashProb c r (drift θ t ω))
      (fun t _ => sub_nonneg.2 (hp t ω).2) fun t _ => by linarith [(hp t ω).1]
    linarith
  nlinarith [(hφ.2 ω).1, (hφ.2 ω).2]

/-- **The crash bound.** Let `r > 0` and let the magnitude law have nonnegative mean and finite second
moment. A test whose mean is at most `α` under every martingale law has power at most `α` plus the
mean of `min(1, ∑ p_t)` under the alternative. -/
theorem power_le_crash (h2 : Integrable (fun x : R => (x : ℝ) ^ 2) ν) (h0 : 0 ≤ ∫ x : R, (x : ℝ) ∂ν)
    {r : R} (hr : 0 < (r : ℝ)) (τ : ℝ≥0) {α : ℝ} {φ : Record R m n → ℝ} (hφ : IsTest φ)
    (h : ∀ Q : Measure (Record R m n), IsMartingaleLaw Q → ∫ ω, φ ω ∂Q ≤ α) :
    power ν φ τ ≤ α + ∫ ω, min 1 (∑ t : Fin n, crashProb (∫ x, (x : ℝ) ∂ν) r
      (drift (noiseMean m n τ) t ω)) ∂alternativeLaw m n ν τ :=
  (power_le_integral_crash h0 hr τ hφ).trans
    (add_le_add_left (h _ (isMartingaleLaw_crash r hr (noiseMean_mem_Icc m n τ) h2 h0)) _)

/-! ### Part (A) for designs -/

theorem WordDesign.integral_law_eq (d : WordDesign) :
    rho d.law * √(secondMoment d.law) = ∫ x : d.radii, (x : ℝ) ∂d.law := by
  rw [rho, div_mul_cancel₀]
  exact (Real.sqrt_pos.2 (secondMoment_pos d)).ne'

theorem WordDesign.integral_law_nonneg (d : WordDesign) : 0 ≤ ∫ x : d.radii, (x : ℝ) ∂d.law :=
  integral_nonneg fun x => (d.radii_pos x x.2).le

theorem crashFraction_ae (d : WordDesign) (τ : ℝ≥0) (r : ℝ) :
    ∀ᵐ ω ∂alternativeLaw d.m d.n d.law τ, ∀ t : Fin d.n, crashFraction d.law τ r t ω =
      crashProb (∫ x : d.radii, (x : ℝ) ∂d.law) r (drift (noiseMean d.m d.n τ) t ω) := by
  have := d.prob
  refine ae_all_iff.2 fun t => ?_
  filter_upwards [signDrift_ae (m := d.m) d.law τ t] with ω h
  rw [crashFraction, h, d.integral_law_eq, crashProb]

/-- **Part (A), the inequality.** For every design, every `τ ≥ 0` (capped at `√h`), every allowed
magnitude `r` and every test whose mean is at most `α` under every martingale law. -/
theorem power_le_crashFraction (d : WordDesign) (τ : ℝ≥0) {r : ℝ} (hr : r ∈ d.radii) {α : ℝ}
    {φ : Record d.radii d.m d.n → ℝ} (hφ : IsTest φ)
    (h : ∀ Q : Measure (Record d.radii d.m d.n), IsMartingaleLaw Q → ∫ ω, φ ω ∂Q ≤ α) :
    power d.law φ τ ≤ α + ∫ ω, min 1 (∑ t : Fin d.n, crashFraction d.law τ r t ω)
      ∂alternativeLaw d.m d.n d.law τ := by
  have := d.prob
  have h1 := power_le_crash (ν := d.law) d.finite_moment d.integral_law_nonneg (r := ⟨r, hr⟩)
    (d.radii_pos r hr) τ hφ h
  refine h1.trans (le_of_eq ?_)
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [crashFraction_ae d τ r] with ω hω
  simp only [hω]

/-- A martingale law is a null law for every `ζ ≥ 0`. -/
theorem IsMartingaleLaw.isNullLaw {Q : Measure (Record R m n)} (h : IsMartingaleLaw Q) {ζ : ℝ}
    (hζ : 0 ≤ ζ) : IsNullLaw ζ Q := by
  refine ⟨h.1, fun t => ⟨(h.2 t).1, ?_⟩⟩
  filter_upwards [(h.2 t).2] with ω hω
  rw [hω, Pi.zero_apply, abs_zero]
  exact mul_nonneg (div_nonneg hζ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem isLevelTest_const {α ζ : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsLevelTest α ζ (fun _ : Record R m n => α) :=
  ⟨⟨measurable_const, fun _ => ⟨h0, h1⟩⟩, fun Q hQ => by have := hQ.1; simp⟩

theorem bddAbove_power (α ζ : ℝ) (ν : Measure R) [IsProbabilityMeasure ν] (τ : ℝ≥0) :
    BddAbove {x | ∃ φ : Record R m n → ℝ, IsLevelTest α ζ φ ∧ x = power ν φ τ} :=
  ⟨1, by rintro x ⟨φ, hφ, rfl⟩; exact (power_mem hφ.1 ν τ).2⟩

theorem le_bestPower {α ζ : ℝ} (ν : Measure R) [IsProbabilityMeasure ν] {φ : Record R m n → ℝ}
    (hφ : IsLevelTest α ζ φ) (τ : ℝ≥0) : power ν φ τ ≤ bestPower α ζ m n ν τ :=
  le_csSup (bddAbove_power α ζ ν τ) ⟨φ, hφ, rfl⟩

theorem alpha_le_bestPower {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ζ : ℝ) (ν : Measure R)
    [IsProbabilityMeasure ν] (τ : ℝ≥0) : α ≤ bestPower α ζ m n ν τ := by
  have h := le_bestPower (m := m) (n := n) ν (isLevelTest_const (ζ := ζ) h0 h1) τ
  rwa [power_const] at h

theorem bestPower_le {α ζ : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ν : Measure R) {τ : ℝ≥0} {b : ℝ}
    (h : ∀ φ : Record R m n → ℝ, IsLevelTest α ζ φ → power ν φ τ ≤ b) :
    bestPower α ζ m n ν τ ≤ b :=
  csSup_le ⟨_, _, isLevelTest_const h0 h1, rfl⟩ (by rintro x ⟨φ, hφ, rfl⟩; exact h φ hφ)

/-- For `0 ≤ α ≤ 1`, `ζ ≥ 0` and an allowed magnitude `r` the best power is at most `α` plus the mean
of `min(1, ∑ p_t(r))` under the alternative. -/
theorem beta_le_crash (d : WordDesign) {α ζ : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hζ : 0 ≤ ζ) (τ : ℝ≥0)
    {r : ℝ} (hr : r ∈ d.radii) :
    d.beta α ζ τ ≤ α + ∫ ω, min 1 (∑ t : Fin d.n, crashProb (∫ x : d.radii, (x : ℝ) ∂d.law) r
      (drift (noiseMean d.m d.n τ) t ω)) ∂alternativeLaw d.m d.n d.law τ := by
  have := d.prob
  exact bestPower_le h0 h1 _ fun φ hφ => power_le_crash (ν := d.law) d.finite_moment
    d.integral_law_nonneg (r := ⟨r, hr⟩) (d.radii_pos r hr) τ hφ.1
    fun Q hQ => hφ.2 Q (hQ.isNullLaw hζ)

theorem exists_radius {R : Set ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ENNReal.ofReal b < supRadius R) :
    ∃ r ∈ R, b < r := by
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 h
  obtain ⟨hr1, hr2⟩ := lt_iSup_iff.1 hr
  exact ⟨r, hr1, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb).1 hr2⟩

/-- **Part (A), unbounded magnitudes.** For `0 ≤ α ≤ 1` and `ζ ≥ 0` the best power is `α` at every
strength when the allowed magnitudes are unbounded. -/
theorem beta_eq_of_unbounded (d : WordDesign) {α ζ : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hζ : 0 ≤ ζ)
    (hR : supRadius d.radii = ⊤) (τ : ℝ≥0) : d.beta α ζ τ = α := by
  have := d.prob
  refine le_antisymm ?_ (alpha_le_bestPower h0 h1 ζ d.law τ)
  have hex : ∀ k : ℕ, ∃ r ∈ d.radii, (k : ℝ) < r := fun k =>
    exists_radius k.cast_nonneg (hR ▸ ENNReal.ofReal_lt_top)
  choose r hr hk using hex
  set c := ∫ x : d.radii, (x : ℝ) ∂d.law
  have hc : 0 ≤ c := d.integral_law_nonneg
  have hr0 : ∀ k, 0 < r k := fun k => d.radii_pos _ (hr k)
  have htop : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun k => (hk k).le) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k => ∫ ω, min 1 (∑ t : Fin d.n, crashProb c (r k)
      (drift (noiseMean d.m d.n τ) t ω)) ∂alternativeLaw d.m d.n d.law τ) atTop (𝓝 0) := by
    have key := tendsto_integral_of_dominated_convergence (μ := alternativeLaw d.m d.n d.law τ)
      (F := fun k ω => min 1 (∑ t : Fin d.n, crashProb c (r k)
        (drift (noiseMean d.m d.n τ) t ω))) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      (fun k => ((Fine.const 1).min (Fine.sum Finset.univ (f := fun (t : Fin d.n) ω =>
        crashProb c (r k) (drift (noiseMean d.m d.n τ) t ω)) fun t _ =>
        fine_crashProb hc (hr0 k) _ t)).1.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun ω => by
        have : 0 ≤ ∑ t : Fin d.n, crashProb c (r k) (drift (noiseMean d.m d.n τ) t ω) :=
          Finset.sum_nonneg fun t _ => (crashProb_mem hc (hr0 k) _).1
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one this)]
        exact min_le_left _ _)
      (ae_of_all _ fun ω => by
        have h2 : ∀ t : Fin d.n, Tendsto (fun k => crashProb c (r k)
            (drift (noiseMean d.m d.n τ) t ω)) atTop (𝓝 0) := fun t =>
          (tendsto_atTop_add_const_right _ _ htop).const_div_atTop _
        have h3 := (tendsto_const_nhds (x := (1 : ℝ))).min
          (tendsto_finsetSum (Finset.univ : Finset (Fin d.n)) fun t _ => h2 t)
        simpa using h3)
    simpa using key
  have h2 := ge_of_tendsto' (hlim.const_add α) fun k => beta_le_crash d h0 h1 hζ τ (hr k)
  simpa using h2

end ConditionalDriftTestPower
