/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.RecordDefs
public import ConditionalDriftTestPower.Fine

/-!
# The likelihood of the alternatives and one-step integration

The fair law is a product law. The alternative has an explicit likelihood with respect to it. A pair
at one time can be integrated out against its own law.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {R : Set ℝ} {m n : ℕ}

/-- Redrawing one coordinate of independent variables does not change their law. -/
theorem measurePreserving_update {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) : MeasurePreserving (fun z : (∀ i, A i) × A i => Function.update z.1 i z.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hm : Measurable fun z : (∀ i, A i) × A i => Function.update z.1 i z.2 := measurable_update'
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun z : (∀ i, A i) × A i => Function.update z.1 i z.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨x, a⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using h j
    · rintro ⟨h, h'⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simpa using h'
      · simpa [hj] using h j
  rw [e, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μ j (s j)) (Finset.mem_univ i)]
  rw [Function.update_self, measure_univ, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Redrawing one coordinate of independent finite variables does not change expectations. -/
theorem integral_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, Finite (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) (f : (∀ i, A i) → ℝ) :
    ∫ x, f x ∂Measure.pi μ = ∫ x, ∫ a, f (Function.update x i a) ∂μ i ∂Measure.pi μ := by
  have hmp := measurePreserving_update μ i
  rw [← integral_prod (f := fun z : (∀ i, A i) × A i => f (Function.update z.1 i z.2))
    Integrable.of_finite, ← hmp.map_eq, integral_map Measurable.of_discrete.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable, hmp.map_eq]

/-- The integral over one random sign. -/
theorem integral_signLaw_eq {θ : ℝ} (h : θ ∈ Set.Icc (-1 : ℝ) 1) (f : ℤˣ → ℝ) :
    ∫ s, f s ∂signLaw θ = (1 + θ) / 2 * f 1 + (1 - θ) / 2 * f (-1) := by
  have i1 : IsFiniteMeasure (ENNReal.ofReal ((1 + θ) / 2) • (Measure.dirac 1 : Measure ℤˣ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have i2 : IsFiniteMeasure (ENNReal.ofReal ((1 - θ) / 2) • (Measure.dirac (-1) : Measure ℤˣ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [signLaw, integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith [h.1]),
    ENNReal.toReal_ofReal (by linarith [h.2]), smul_eq_mul, smul_eq_mul]

theorem integral_signLaw_zero (f : ℤˣ → ℝ) :
    ∫ s, f s ∂signLaw 0 = (f 1 + f (-1)) / 2 := by
  rw [integral_signLaw_eq (by norm_num)]; ring

instance isProbabilityMeasure_signLaw_zero : IsProbabilityMeasure (signLaw 0) :=
  isProbabilityMeasure_signLaw (by norm_num)

instance isProbabilityMeasure_alternative (ν : Measure R) [IsProbabilityMeasure ν] (τ : ℝ≥0) :
    IsProbabilityMeasure (alternativeLaw m n ν τ) := isProbabilityMeasure_alternativeLaw ν τ

/-- The fair law of one sign and one magnitude. -/
noncomputable abbrev stepLaw (ν : Measure R) : Measure (ℤˣ × R) := (signLaw 0).prod ν

/-- The word that is current at step `t`. -/
def recWord (ω : Record R m n) (t : ℕ) : Fin m → ℤˣ := fun k => lineSign ω (t + k)

theorem lineSign_step (ω : Record R m n) (t : Fin n) : lineSign ω (t + m) = (ω.2 t).1 := by
  have h2 : (t : ℕ) + m - m < n := by omega
  have e : (⟨(t : ℕ) + m - m, h2⟩ : Fin n) = t := Fin.ext (show (t : ℕ) + m - m = t by omega)
  rw [lineSign, dite_eq_right (by omega), dite_eq_left h2, e]

theorem signWord_eq_recWord (z : Ingredients R m n) {t : ℕ} (ht : t ≤ n) :
    signWord z.1 z.2.1 z.2.2.1 t = recWord (buildRecord z) t := by
  funext k
  rw [signWord_eq z t ht k, recWord, lineSign]
  split_ifs with h h'
  · rfl
  · rfl
  · omega

/-! ### Functions of the signs -/

/-- All signs of a record. -/
def signs (ω : Record R m n) : (Fin m → ℤˣ) × (Fin n → ℤˣ) := (ω.1, fun t => (ω.2 t).1)

theorem measurable_signs : Measurable (signs : Record R m n → _) := by
  unfold signs
  fun_prop

theorem lineSign_congr {ω ω' : Record R m n} (h : signs ω = signs ω') : lineSign ω = lineSign ω' := by
  have h1 : ω.1 = ω'.1 := congrArg (fun x : (Fin m → ℤˣ) × (Fin n → ℤˣ) => x.1) h
  have h2 : ∀ t, (ω.2 t).1 = (ω'.2 t).1 := fun t =>
    congrFun (congrArg (fun x : (Fin m → ℤˣ) × (Fin n → ℤˣ) => x.2) h) t
  funext p
  unfold lineSign
  split_ifs
  · rw [h1]
  · exact h2 _
  · rfl

/-- A function of the signs is measurable and bounded. -/
theorem fine_lineSign (F : (ℕ → ℤˣ) → ℝ) {A : Type*} [MeasurableSpace A] {g : A → Record R m n}
    (hg : Measurable g) : Fine fun a => F (lineSign (g a)) :=
  Fine.of_factors (measurable_signs.comp hg) fun _ _ h => congrArg F (lineSign_congr h)

/-- The noises that produce a given record under hidden signs `H`. -/
def recNoise (H : (Fin m → ℤˣ) → ℤˣ) (ω : Record R m n) (t : Fin n) : ℤˣ :=
  H (recWord ω t) * (ω.2 t).1

theorem recNoise_buildRecord (z : Ingredients R m n) :
    recNoise z.2.1 (buildRecord z) = z.2.2.1 := by
  funext t
  rw [recNoise, ← signWord_eq_recWord z t.2.le]
  show z.2.1 _ * (z.2.1 _ * z.2.2.1 t) = _
  rw [← mul_assoc, Int.units_mul_self, one_mul]

/-- The likelihood of the noise mean `θ` relative to fair signs, given the hidden signs. -/
noncomputable def hiddenLik (θ : ℝ) (H : (Fin m → ℤˣ) → ℤˣ) (ω : Record R m n) : ℝ :=
  ∏ t : Fin n, (1 + θ * (((H (recWord ω t) * (ω.2 t).1 : ℤˣ) : ℤ) : ℝ))

/-- The likelihood of the noise mean `θ` relative to fair signs. -/
noncomputable def mixLik (θ : ℝ) (ω : Record R m n) : ℝ :=
  ∫ H, hiddenLik θ H ω ∂(Measure.pi fun _ : Fin m → ℤˣ => signLaw 0)

theorem hiddenLik_congr (θ : ℝ) (H : (Fin m → ℤˣ) → ℤˣ) {ω ω' : Record R m n}
    (h : signs ω = signs ω') : hiddenLik θ H ω = hiddenLik θ H ω' := by
  unfold hiddenLik recWord
  rw [lineSign_congr h]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [show (ω.2 t).1 = (ω'.2 t).1 from
    congrFun (congrArg (fun x : (Fin m → ℤˣ) × (Fin n → ℤˣ) => x.2) h) t]

theorem fine_hiddenLik (θ : ℝ) {A : Type*} [MeasurableSpace A] {H : A → (Fin m → ℤˣ) → ℤˣ}
    (hH : Measurable H) {g : A → Record R m n} (hg : Measurable g) :
    Fine fun a => hiddenLik θ (H a) (g a) :=
  Fine.of_factors (hH.prodMk (measurable_signs.comp hg)) fun a b h => by
    have h1 : H a = H b := congrArg Prod.fst h
    rw [h1]
    exact hiddenLik_congr θ _ (congrArg Prod.snd h)

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_mixLik (θ : ℝ) {A : Type*} [MeasurableSpace A] {g : A → Record R m n}
    (hg : Measurable g) : Fine fun a => mixLik θ (g a) :=
  Fine.of_factors (measurable_signs.comp hg) fun a b h => by
    unfold mixLik
    simp only [hiddenLik_congr θ _ h]

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_mixLik' (θ : ℝ) : Fine (mixLik θ : Record R m n → ℝ) := fine_mixLik θ measurable_id

theorem integral_pi_signLaw {θ : ℝ} (h : θ ∈ Set.Icc (-1 : ℝ) 1) (f : (Fin n → ℤˣ) → ℝ) :
    ∫ E, f E ∂(Measure.pi fun _ : Fin n => signLaw θ) =
      ∑ E, (∏ t, (1 + θ * (((E t : ℤˣ) : ℤ) : ℝ)) / 2) * f E := by
  have := isProbabilityMeasure_signLaw h
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  have h1 := h.1
  have h2 := h.2
  rcases Int.units_eq_one_or (E t) with e | e <;> rw [e] <;>
    simp [signLaw, ENNReal.toReal_ofReal, show 0 ≤ (1 + θ) / 2 by linarith,
      show 0 ≤ (1 - θ) / 2 by linarith, ← sub_eq_add_neg]

theorem buildRecord_bijective (s₀ : Fin m → ℤˣ) (H : (Fin m → ℤˣ) → ℤˣ) (r : Fin n → R) :
    Function.Bijective fun E : Fin n → ℤˣ => fun t =>
      ((buildRecord (s₀, H, E, r) : Record R m n).2 t).1 := by
  refine Finite.injective_iff_bijective.1 fun E E' h => ?_
  have e : (buildRecord (s₀, H, E, r) : Record R m n) = buildRecord (s₀, H, E', r) :=
    Prod.ext rfl (funext fun t => Prod.ext (congrFun h t) rfl)
  exact (recNoise_buildRecord (s₀, H, E, r)).symm.trans
    ((congrArg (recNoise H) e).trans (recNoise_buildRecord (s₀, H, E', r)))

/-- Integration over the noises with mean `θ` is integration over fair signs of the record against
the likelihood. -/
theorem integral_noise {θ : ℝ} (h : θ ∈ Set.Icc (-1 : ℝ) 1) (s₀ : Fin m → ℤˣ)
    (H : (Fin m → ℤˣ) → ℤˣ) (r : Fin n → R) (φ : Record R m n → ℝ) :
    ∫ E, φ (buildRecord (s₀, H, E, r)) ∂(Measure.pi fun _ : Fin n => signLaw θ) =
      ∫ E, hiddenLik θ H (s₀, fun t => (E t, r t)) * φ (s₀, fun t => (E t, r t))
        ∂(Measure.pi fun _ : Fin n => signLaw 0) := by
  rw [integral_pi_signLaw h, integral_pi_signLaw (by norm_num)]
  refine Fintype.sum_bijective _ (buildRecord_bijective s₀ H r) _ _ fun E => ?_
  have e : ((s₀, fun t => (((buildRecord (s₀, H, E, r) : Record R m n).2 t).1, r t)) :
      Record R m n) = buildRecord (s₀, H, E, r) := rfl
  rw [e]
  simp only [zero_mul, add_zero, ← mul_assoc]
  congr 1
  rw [hiddenLik, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have := congrFun (recNoise_buildRecord (s₀, H, E, r)) t
  rw [recNoise] at this
  rw [this]; ring

/-- The product form of the fair law: independent fair signs and independent magnitudes. -/
noncomputable def productLaw (m n : ℕ) (ν : Measure R) : Measure (Record R m n) :=
  (Measure.pi fun _ => signLaw 0).prod (Measure.pi fun _ => stepLaw ν)

variable (ν : Measure R) [IsProbabilityMeasure ν]

instance isProbabilityMeasure_productLaw : IsProbabilityMeasure (productLaw m n ν) := by
  unfold productLaw; infer_instance

theorem integral_productLaw {φ : Record R m n → ℝ} (hφ : Fine φ) :
    ∫ ω, φ ω ∂productLaw m n ν = ∫ s₀, ∫ r, ∫ E, φ (s₀, fun t => (E t, r t))
      ∂(Measure.pi fun _ : Fin n => signLaw 0) ∂(Measure.pi fun _ : Fin n => ν)
      ∂(Measure.pi fun _ : Fin m => signLaw 0) := by
  rw [productLaw, integral_prod _ (hφ.integrable _)]
  refine integral_congr_ae (ae_of_all _ fun s₀ => ?_)
  have h := measurePreserving_arrowProdEquivProdArrow ℤˣ R (Fin n) (fun _ => signLaw 0)
    (fun _ => ν)
  have h' := h.symm.integral_comp' (g := fun x : Fin n → ℤˣ × R => φ (s₀, x))
  show ∫ x, φ (s₀, x) ∂(Measure.pi fun _ => stepLaw ν) = _
  rw [← h', integral_prod_symm]
  · rfl
  · refine Fine.integrable (hφ.app (g := fun z : (Fin n → ℤˣ) × (Fin n → R) =>
      (s₀, fun t => (z.1 t, z.2 t))) (by fun_prop)) _

theorem integral_alternative {θ : ℝ} (h : θ ∈ Set.Icc (-1 : ℝ) 1) {φ : Record R m n → ℝ}
    (hφ : Fine φ) :
    ∫ ω, φ ω ∂(ingredientLaw m n θ ν).map buildRecord =
      ∫ ω, mixLik θ ω * φ ω ∂productLaw m n ν := by
  have := isProbabilityMeasure_signLaw h
  have hb := measurable_buildRecord (R := R) (m := m) (n := n)
  rw [integral_map hb.aemeasurable hφ.1.aestronglyMeasurable, ingredientLaw,
    integral_prod _ ((hφ.app hb).integrable _), integral_productLaw ν of_shape]
  refine integral_congr_ae (ae_of_all _ fun s₀ => ?_)
  show ∫ z, φ (buildRecord (s₀, z)) ∂_ = _
  rw [integral_prod (fun z => φ (buildRecord (s₀, z))) ((hφ.app (g := fun z => buildRecord (s₀, z))
    (hb.comp (measurable_const.prodMk measurable_id))).integrable _)]
  have mE : Measurable fun z : ((Fin m → ℤˣ) → ℤˣ) × (Fin n → R) × (Fin n → ℤˣ) =>
      ((s₀, fun t => (z.2.2 t, z.2.1 t)) : Record R m n) := by fun_prop
  have fE : Fine fun z : ((Fin m → ℤˣ) → ℤˣ) × (Fin n → R) × (Fin n → ℤˣ) =>
      hiddenLik θ z.1 (s₀, fun t => (z.2.2 t, z.2.1 t)) * φ (s₀, fun t => (z.2.2 t, z.2.1 t)) :=
    (fine_hiddenLik θ measurable_fst mE).mul (hφ.app mE)
  have e1 : ∀ H : (Fin m → ℤˣ) → ℤˣ, ∫ y : (Fin n → ℤˣ) × (Fin n → R),
      φ (buildRecord (s₀, H, y)) ∂((Measure.pi fun _ => signLaw θ).prod
        (Measure.pi fun _ => ν)) =
      ∫ r, ∫ E, hiddenLik θ H (s₀, fun t => (E t, r t)) * φ (s₀, fun t => (E t, r t))
        ∂(Measure.pi fun _ : Fin n => signLaw 0) ∂(Measure.pi fun _ => ν) := fun H => by
    rw [integral_prod_symm (fun y => φ (buildRecord (s₀, H, y)))
      ((hφ.app (g := fun y => buildRecord (s₀, H, y)) (hb.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).integrable _)]
    exact integral_congr_ae (ae_of_all _ fun r => integral_noise h s₀ H r φ)
  rw [integral_congr_ae (ae_of_all _ e1), integral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun r => ?_)
    show ∫ H, ∫ E, _ ∂_ ∂_ = _
    rw [integral_integral_swap]
    · refine integral_congr_ae (ae_of_all _ fun E => ?_)
      show ∫ H, _ ∂_ = _
      rw [integral_mul_const]
      rfl
    · exact Fine.integrable (fE.app (g := fun z : ((Fin m → ℤˣ) → ℤˣ) × (Fin n → ℤˣ) =>
        (z.1, r, z.2)) (by fun_prop)) _
  · have f1 := fE.app (g := fun z : (((Fin m → ℤˣ) → ℤˣ) × (Fin n → R)) × (Fin n → ℤˣ) =>
        (z.1.1, z.1.2, z.2)) (by fun_prop)
    have f2 := Fine.integral (F := fun (z : ((Fin m → ℤˣ) → ℤˣ) × (Fin n → R)) (E : Fin n → ℤˣ) =>
      hiddenLik θ z.1 (s₀, fun t => (E t, z.2 t)) * φ (s₀, fun t => (E t, z.2 t))) f1
      (Measure.pi fun _ => signLaw 0)
    exact f2.integrable _

theorem mixLik_zero (ω : Record R m n) : mixLik 0 ω = 1 := by simp [mixLik, hiddenLik]

omit [IsProbabilityMeasure ν] in
theorem alternativeLaw_zero : alternativeLaw m n ν 0 = (ingredientLaw m n 0 ν).map buildRecord := by
  rw [alternativeLaw, noiseMean_zero]

theorem fine_indicator {A : Type*} [MeasurableSpace A] {s : Set A} (hs : MeasurableSet s) :
    Fine (s.indicator 1 : A → ℝ) :=
  ⟨measurable_one.indicator hs, 1, fun a => by
    by_cases h : a ∈ s <;> simp [h]⟩

/-- The fair law is the product law. -/
theorem fairLaw_eq : fairLaw m n ν = productLaw m n ν := by
  refine Measure.ext fun s hs => ?_
  have h := integral_alternative (m := m) (n := n) (θ := 0) ν (by norm_num) (fine_indicator hs)
  simp only [mixLik_zero, one_mul] at h
  rw [← alternativeLaw_zero, integral_indicator_one hs, integral_indicator_one hs] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h

theorem integral_alternativeLaw (τ : ℝ≥0) {φ : Record R m n → ℝ} (hφ : Fine φ) :
    ∫ ω, φ ω ∂alternativeLaw m n ν τ =
      ∫ ω, mixLik (noiseMean m n τ) ω * φ ω ∂fairLaw m n ν := by
  rw [fairLaw_eq]
  exact integral_alternative ν (noiseMean_mem m n τ) hφ

/-- The power of a test is its fair mean against the likelihood. -/
theorem power_eq_mixLik {φ : Record R m n → ℝ} (hφ : Fine φ) (τ : ℝ≥0) :
    power ν φ τ = ∫ ω, mixLik (noiseMean m n τ) ω * φ ω ∂fairLaw m n ν :=
  integral_alternativeLaw ν τ hφ

/-! ### One-step integration -/

omit [IsProbabilityMeasure ν] in
/-- Replace the pair at time `t`. -/
def redraw (t : Fin n) (z : Record R m n × (ℤˣ × R)) : Record R m n :=
  (z.1.1, Function.update z.1.2 t z.2)

theorem measurePreserving_redraw (t : Fin n) :
    MeasurePreserving (redraw t) ((fairLaw m n ν).prod (stepLaw ν)) (fairLaw m n ν) := by
  rw [fairLaw_eq, productLaw]
  have h1 := measurePreserving_prodAssoc (Measure.pi fun _ : Fin m => signLaw 0)
    (Measure.pi fun _ : Fin n => stepLaw ν) (stepLaw ν)
  exact ((MeasurePreserving.id _).prod
    (measurePreserving_update (fun _ : Fin n => stepLaw ν) t)).comp h1

theorem measurePreserving_pair (t : Fin n) :
    MeasurePreserving (fun ω : Record R m n => ω.2 t) (fairLaw m n ν) (stepLaw ν) := by
  rw [fairLaw_eq, productLaw]
  exact (measurePreserving_eval (fun _ : Fin n => stepLaw ν) t).comp measurePreserving_snd

/-- `f` depends only on the initial signs and on the pairs before time `t`. -/
def PastDep {β : Type*} (t : ℕ) (f : Record R m n → β) : Prop :=
  ∀ ω ω' : Record R m n, ω.1 = ω'.1 → (∀ s : Fin n, s.1 < t → ω.2 s = ω'.2 s) → f ω = f ω'

theorem PastDep.mono {β : Type*} {s t : ℕ} {f : Record R m n → β} (h : PastDep s f) (hst : s ≤ t) :
    PastDep t f := fun ω ω' h1 h2 => h ω ω' h1 fun r hr => h2 r (hr.trans_le hst)

theorem PastDep.comp₂ {β γ δ : Type*} {t : ℕ} {f : Record R m n → β} {g : Record R m n → γ}
    (hf : PastDep t f) (hg : PastDep t g) (F : β → γ → δ) : PastDep t fun ω => F (f ω) (g ω) :=
  fun ω ω' h1 h2 => by show F _ _ = F _ _; rw [hf ω ω' h1 h2, hg ω ω' h1 h2]

theorem PastDep.comp {β γ : Type*} {t : ℕ} {f : Record R m n → β} (hf : PastDep t f) (F : β → γ) :
    PastDep t fun ω => F (f ω) :=
  fun ω ω' h1 h2 => by show F _ = F _; rw [hf ω ω' h1 h2]

theorem PastDep.const {β : Type*} {t : ℕ} (c : β) : PastDep t fun _ : Record R m n => c :=
  fun _ _ _ _ => rfl

theorem PastDep.sum {ι β : Type*} [AddCommMonoid β] {t : ℕ} {s : Finset ι}
    {f : ι → Record R m n → β} (h : ∀ i ∈ s, PastDep t (f i)) : PastDep t fun ω => ∑ i ∈ s, f i ω :=
  fun ω ω' h1 h2 => Finset.sum_congr rfl fun i hi => h i hi ω ω' h1 h2

theorem PastDep.prod {ι β : Type*} [CommMonoid β] {t : ℕ} {s : Finset ι}
    {f : ι → Record R m n → β} (h : ∀ i ∈ s, PastDep t (f i)) : PastDep t fun ω => ∏ i ∈ s, f i ω :=
  fun ω ω' h1 h2 => Finset.prod_congr rfl fun i hi => h i hi ω ω' h1 h2

theorem pastDep_step (s : Fin n) {t : ℕ} (h : s.1 < t) : PastDep t fun ω : Record R m n => ω.2 s :=
  fun _ _ _ h2 => h2 s h

theorem pastDep_lineSign {p t : ℕ} (h : p < t + m) :
    PastDep t fun ω : Record R m n => lineSign ω p := fun ω ω' h1 h2 => by
  show lineSign ω p = lineSign ω' p
  unfold lineSign
  split_ifs with h3 h4
  · rw [h1]
  · rw [h2 ⟨p - m, h4⟩ (by show p - m < t; omega)]
  · rfl

theorem pastDep_recWord (t : ℕ) : PastDep t fun ω : Record R m n => recWord ω t :=
  fun ω ω' h1 h2 => funext fun k => pastDep_lineSign (by omega) ω ω' h1 h2

theorem matches_congr {s s' : ℕ → ℤˣ} {ℓ i t : ℕ} (hi : ∀ p < i + ℓ, s p = s' p)
    (ht : ∀ p < t + ℓ, s p = s' p) : Matches s ℓ i t ↔ Matches s' ℓ i t :=
  forall₂_congr fun k hk => by rw [hi _ (by omega), ht _ (by omega)]

theorem wordSum_congr {s s' : ℕ → ℤˣ} {ℓ t : ℕ} (h : ∀ p < t + ℓ, s p = s' p) :
    wordSum s ℓ t = wordSum s' ℓ t := by
  unfold wordSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [h (i + ℓ) (by omega)]
  exact ite_congr (propext (matches_congr (fun p hp => h p (by omega)) h)) (fun _ => rfl) fun _ => rfl

theorem pastDep_wordSum (t : ℕ) : PastDep t fun ω : Record R m n => wordSum (lineSign ω) m t :=
  fun ω ω' h1 h2 => wordSum_congr fun _ hp => pastDep_lineSign hp ω ω' h1 h2

theorem pastDep_score (t : ℕ) : PastDep t fun ω : Record R m n => score ω t :=
  (pastDep_wordSum t).comp fun T : ℤ => (T : ℝ) / √(pairClock m n)

open Classical in
theorem pastDep_chanScore (lam : ℝ≥0∞) (j t : ℕ) :
    PastDep t fun ω : Record R m n => chanScore lam j ω t :=
  (pastDep_wordSum t).comp fun T : ℤ => if Sel lam j T then (T : ℝ) / √(pairClock m n) else 0

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_score (t : ℕ) {A : Type*} [MeasurableSpace A] {g : A → Record R m n}
    (hg : Measurable g) : Fine fun a => score (g a) t :=
  fine_lineSign (fun s => (wordSum s m t : ℝ) / √(pairClock m n)) hg

open Classical in
@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_chanScore (lam : ℝ≥0∞) (j t : ℕ) {A : Type*} [MeasurableSpace A]
    {g : A → Record R m n} (hg : Measurable g) : Fine fun a => chanScore lam j (g a) t :=
  fine_lineSign (fun s => if Sel lam j (wordSum s m t) then (wordSum s m t : ℝ) / √(pairClock m n)
    else 0) hg

/-- Under the fair law, the pair at time `t` can be integrated out against its own law when the
other factor depends on the past only. -/
theorem integral_step (t : Fin n) {Φ : Record R m n → ℤˣ × R → ℝ}
    (hΦ : ∀ a, PastDep t fun ω => Φ ω a) (hi : Integrable (fun ω => Φ ω (ω.2 t)) (fairLaw m n ν)) :
    ∫ ω, Φ ω (ω.2 t) ∂fairLaw m n ν = ∫ ω, ∫ a, Φ ω a ∂stepLaw ν ∂fairLaw m n ν := by
  have hmp := measurePreserving_redraw (m := m) ν t
  have e : ∀ z : Record R m n × (ℤˣ × R), Φ (redraw t z) ((redraw t z).2 t) = Φ z.1 z.2 := fun z => by
    show Φ (z.1.1, Function.update z.1.2 t z.2) (Function.update z.1.2 t z.2 t) = _
    rw [Function.update_self]
    exact hΦ z.2 _ _ rfl fun s hs => Function.update_of_ne (Fin.ne_of_lt hs) _ _
  have hi' : Integrable (fun z : Record R m n × (ℤˣ × R) => Φ z.1 z.2)
      ((fairLaw m n ν).prod (stepLaw ν)) :=
    (hmp.integrable_comp_of_integrable hi).congr (ae_of_all _ e)
  have h1 := integral_map (μ := (fairLaw m n ν).prod (stepLaw ν)) hmp.measurable.aemeasurable
    (f := fun ω => Φ ω (ω.2 t)) (by rw [hmp.map_eq]; exact hi.aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  rw [h1, integral_congr_ae (ae_of_all _ e), integral_prod _ hi']

/-- The integral over one pair: average the two signs and then the magnitudes. -/
theorem integral_stepLaw {g : ℤˣ × R → ℝ} (hg : Integrable g (stepLaw ν)) :
    ∫ a, g a ∂stepLaw ν = ∫ r, (g (1, r) + g (-1, r)) / 2 ∂ν := by
  rw [integral_prod_symm _ hg]
  exact integral_congr_ae (ae_of_all _ fun r => integral_signLaw_zero _)

end ConditionalDriftTestPower
