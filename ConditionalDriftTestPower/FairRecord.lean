/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.RecordBasics

/-!
# The law with fair signs

At strength zero all signs are fair. Flipping the noise at one time shows that every conditional
mean of a sign and of a price change is zero, so for magnitudes with a finite second moment this law
is a martingale law. A martingale law is a null law for every `ζ ≥ 0`.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {R : Set ℝ} {m n : ℕ}

/-- Flip the noise at time `t`. -/
def flipNoise (t : Fin n) (z : Ingredients R m n) : Ingredients R m n :=
  (z.1, z.2.1, fun s => if s = t then -z.2.2.1 s else z.2.2.1 s, z.2.2.2)

theorem signLaw_zero_neg : MeasurePreserving (fun s : ℤˣ => -s) (signLaw 0) (signLaw 0) := by
  have h : Measurable fun s : ℤˣ => -s := Measurable.of_discrete
  refine ⟨h, ?_⟩
  rw [signLaw, Measure.map_add _ _ h, Measure.map_smul, Measure.map_smul, Measure.map_dirac,
    Measure.map_dirac, neg_neg, add_comm, add_zero, sub_zero] <;> exact h.aemeasurable

theorem measurePreserving_flipNoise (t : Fin n) (ν : Measure R) [IsProbabilityMeasure ν] :
    MeasurePreserving (flipNoise t) (ingredientLaw m n 0 ν) (ingredientLaw m n 0 ν) := by
  have p0 := isProbabilityMeasure_signLaw (θ := 0) (by norm_num)
  have h : MeasurePreserving (fun (E : Fin n → ℤˣ) (s : Fin n) => if s = t then -E s else E s)
      (Measure.pi fun _ => signLaw 0) (Measure.pi fun _ => signLaw 0) := by
    refine measurePreserving_pi (f := fun s (x : ℤˣ) => if s = t then -x else x) _ _ fun s => ?_
    by_cases hs : s = t
    · simpa [hs] using signLaw_zero_neg
    · have e : (fun x : ℤˣ => if s = t then -x else x) = id := funext fun x => ite_eq_right hs
      rw [e]
      exact MeasurePreserving.id (signLaw 0)
  exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
    (h.prod (MeasurePreserving.id _)))

/-- The word at time `s` depends only on the noises before `s`. -/
theorem signWord_congr (s₀ : Fin m → ℤˣ) (H : (Fin m → ℤˣ) → ℤˣ) {E E' : Fin n → ℤˣ} (s : ℕ)
    (h : ∀ i : Fin n, i.1 < s → E i = E' i) : signWord s₀ H E s = signWord s₀ H E' s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have ih' := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    by_cases hs : s < n
    · rw [signWord, signWord, dite_eq_left hs, dite_eq_left hs, ih', h ⟨s, hs⟩ (Nat.lt_succ_self s)]
    · rw [signWord, signWord, dite_eq_right hs, dite_eq_right hs, ih']

theorem history_flipNoise (t : Fin n) (z : Ingredients R m n) :
    history t (buildRecord (flipNoise t z)) = history t (buildRecord z) := by
  refine Prod.ext rfl (funext fun s => ?_)
  have hs : s.1 < t := s.2
  have e : signWord z.1 z.2.1 (flipNoise t z).2.2.1 s.1 = signWord z.1 z.2.1 z.2.2.1 s.1 :=
    signWord_congr _ _ _ fun i hi => ite_eq_right (ne_of_lt (lt_trans (Fin.lt_def.2 hi) hs))
  refine Prod.ext ?_ rfl
  show z.2.1 (signWord z.1 z.2.1 (flipNoise t z).2.2.1 s.1) * (flipNoise t z).2.2.1 s.1 =
    z.2.1 (signWord z.1 z.2.1 z.2.2.1 s.1) * z.2.2.1 s.1
  rw [e]
  congr 1
  exact ite_eq_right hs.ne

theorem signValue_flipNoise (t : Fin n) (z : Ingredients R m n) :
    signValue t (buildRecord (flipNoise t z)) = -signValue t (buildRecord z) := by
  have e : signWord z.1 z.2.1 (flipNoise t z).2.2.1 t = signWord z.1 z.2.1 z.2.2.1 t :=
    signWord_congr _ _ _ fun i hi => ite_eq_right (ne_of_lt (Fin.lt_def.2 hi))
  have h : ((buildRecord (flipNoise t z)).2 t).1 = -((buildRecord z).2 t).1 := by
    show z.2.1 (signWord z.1 z.2.1 (flipNoise t z).2.2.1 t) * (flipNoise t z).2.2.1 t =
      -(z.2.1 (signWord z.1 z.2.1 z.2.2.1 t) * z.2.2.1 t)
    rw [e, ← mul_neg]
    congr 1
    exact ite_eq_left rfl
  rw [signValue, signValue, h]
  push_cast
  ring

theorem priceChange_flipNoise (t : Fin n) (z : Ingredients R m n) :
    priceChange t (buildRecord (flipNoise t z)) = -priceChange t (buildRecord z) := by
  have hr : ((buildRecord (flipNoise t z)).2 t).2 = ((buildRecord z).2 t).2 := rfl
  rw [priceChange, priceChange, signValue_flipNoise, hr]
  ring

/-- Under fair signs a variable that changes sign with the noise at time `t` has conditional mean
zero given the past of `t`. -/
theorem condExp_fair_eq_zero (ν : Measure R) [IsProbabilityMeasure ν] (t : Fin n)
    {f : Record R m n → ℝ} (hf : Measurable f) (hi : Integrable f (alternativeLaw m n ν 0))
    (hflip : ∀ z, f (buildRecord (flipNoise t z)) = -f (buildRecord z)) :
    (alternativeLaw m n ν 0)[f | pastSigma t] =ᵐ[alternativeLaw m n ν 0] 0 := by
  have hP := isProbabilityMeasure_alternativeLaw (m := m) (n := n) ν 0
  refine (ae_eq_condExp_of_forall_setIntegral_eq (pastSigma_le t) hi
    (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  have hB : MeasurableSet A := pastSigma_le t _ hA
  obtain ⟨B, -, rfl⟩ := hA
  suffices h : ∫ ω in history t ⁻¹' B, f ω ∂alternativeLaw m n ν 0 = 0 by
    rw [h]; simp
  have hGm : Measurable ((history t ⁻¹' B : Set (Record R m n)).indicator f) := hf.indicator hB
  rw [← integral_indicator hB, alternativeLaw, noiseMean_zero,
    integral_map measurable_buildRecord.aemeasurable hGm.aestronglyMeasurable]
  set G : Ingredients R m n → ℝ := fun z =>
    (history t ⁻¹' B : Set (Record R m n)).indicator f (buildRecord z) with hG
  have h1 : ∀ z, G (flipNoise t z) = -G z := fun z => by
    have hmem : buildRecord (flipNoise t z) ∈ (history t ⁻¹' B : Set (Record R m n)) ↔
        buildRecord z ∈ (history t ⁻¹' B : Set (Record R m n)) := by
      rw [Set.mem_preimage, Set.mem_preimage, history_flipNoise]
    by_cases hz : buildRecord z ∈ (history t ⁻¹' B : Set (Record R m n))
    · simp only [hG]
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.2 hz), hflip]
    · simp only [hG]
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h => hz (hmem.1 h), neg_zero]
  have h2 : ∫ z, G (flipNoise t z) ∂ingredientLaw m n 0 ν = ∫ z, G z ∂ingredientLaw m n 0 ν := by
    have h3 := integral_map (μ := ingredientLaw m n 0 ν)
      (measurePreserving_flipNoise (m := m) t ν).measurable.aemeasurable (f := G)
      (hGm.comp measurable_buildRecord).aestronglyMeasurable
    rw [(measurePreserving_flipNoise t ν).map_eq] at h3
    exact h3.symm
  rw [funext h1, integral_neg] at h2
  linarith

/-- At strength zero every conditional sign mean is zero. -/
theorem signDrift_fair (ν : Measure R) [IsProbabilityMeasure ν] (t : Fin n) :
    signDrift (m := m) ν 0 t =ᵐ[alternativeLaw m n ν 0] 0 := by
  have hP := isProbabilityMeasure_alternativeLaw (m := m) (n := n) ν 0
  refine condExp_fair_eq_zero ν t (measurable_signValue t) ?_ (signValue_flipNoise t)
  exact Integrable.of_bound (measurable_signValue t).aestronglyMeasurable 1
    (ae_of_all _ fun ω => (abs_signValue t ω).le)

/-- The magnitude at time `t` has law `ν` under every alternative, so squared price changes are
integrable when `ν` has a finite second moment. -/
theorem integrable_sq_priceChange (ν : Measure R) [IsProbabilityMeasure ν]
    (hν : Integrable (fun r : R => (r : ℝ) ^ 2) ν) (τ : ℝ≥0) (t : Fin n) :
    Integrable (fun ω => priceChange t ω ^ 2) (alternativeLaw m n ν τ) := by
  have p0 := isProbabilityMeasure_signLaw (θ := 0) (by norm_num)
  have p1 := isProbabilityMeasure_signLaw (noiseMean_mem m n τ)
  have hmp : MeasurePreserving (fun z : Ingredients R m n => z.2.2.2 t)
      (ingredientLaw m n (noiseMean m n τ) ν) ν :=
    (measurePreserving_eval (fun _ : Fin n => ν) t).comp
      (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd))
  rw [alternativeLaw, integrable_map_measure
    ((measurable_priceChange t).pow_const 2).aestronglyMeasurable
    measurable_buildRecord.aemeasurable]
  refine ((hmp.integrable_comp hν.aestronglyMeasurable).2 hν).congr (ae_of_all _ fun z => ?_)
  show ((z.2.2.2 t : R) : ℝ) ^ 2 = priceChange t (buildRecord z) ^ 2
  have h : signValue t (buildRecord z) ^ 2 = 1 := by rw [← sq_abs, abs_signValue, one_pow]
  rw [priceChange, mul_pow, h, one_mul]
  rfl

/-- The law with fair signs is a martingale law. -/
theorem isMartingaleLaw_fair (ν : Measure R) [IsProbabilityMeasure ν]
    (hν : Integrable (fun r : R => (r : ℝ) ^ 2) ν) : IsMartingaleLaw (alternativeLaw m n ν 0) := by
  have hP := isProbabilityMeasure_alternativeLaw (m := m) (n := n) ν 0
  refine ⟨hP, fun t => ⟨integrable_sq_priceChange ν hν 0 t, ?_⟩⟩
  refine condExp_fair_eq_zero ν t (measurable_priceChange t) ?_ (priceChange_flipNoise t)
  exact ((memLp_two_iff_integrable_sq (measurable_priceChange t).aestronglyMeasurable).2
    (integrable_sq_priceChange ν hν 0 t)).integrable one_le_two

theorem driftCap_nonneg {ζ : ℝ} (hζ : 0 ≤ ζ) (m n : ℕ) : 0 ≤ driftCap ζ m n :=
  div_nonneg hζ (Real.sqrt_nonneg _)

/-- For `ζ ≥ 0` the martingale laws are the null laws with conditional means zero. -/
theorem isMartingaleLaw_iff {ζ : ℝ} (hζ : 0 ≤ ζ) (Q : Measure (Record R m n)) :
    IsMartingaleLaw Q ↔
      IsNullLaw ζ Q ∧ ∀ t : Fin n, Q[priceChange t | pastSigma t] =ᵐ[Q] 0 := by
  refine ⟨fun h => ⟨⟨h.1, fun t => ⟨(h.2 t).1, ?_⟩⟩, fun t => (h.2 t).2⟩,
    fun h => ⟨h.1.1, fun t => ⟨(h.1.2 t).1, h.2 t⟩⟩⟩
  filter_upwards [(h.2 t).2] with ω hω
  rw [hω, Pi.zero_apply, abs_zero]
  exact mul_nonneg (driftCap_nonneg hζ m n) (Real.sqrt_nonneg _)

/-- A level-`α` test has power at most `α` at strength zero. -/
theorem power_zero_le {α ζ : ℝ} (hζ : 0 ≤ ζ) (ν : Measure R) [IsProbabilityMeasure ν]
    (hν : Integrable (fun r : R => (r : ℝ) ^ 2) ν) {φ : Record R m n → ℝ}
    (hφ : IsLevelTest α ζ φ) : power ν φ 0 ≤ α :=
  hφ.2 _ ((isMartingaleLaw_iff hζ _).1 (isMartingaleLaw_fair ν hν)).1

end ConditionalDriftTestPower
