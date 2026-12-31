/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Basic facts about the record

The alternative laws are probability measures when the magnitude law is one, a point mass is a null
law exactly when `|X_t| ≤ κ |X_t|` at every time, with the drift cap `κ`, and constant tests have
constant power.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

instance measurableSingletonClass_sign : MeasurableSingletonClass ℤˣ where
  measurableSet_singleton s := ⟨{(s : ℤ)}, measurableSet_singleton _, by ext; simp [Units.ext_iff]⟩

theorem isProbabilityMeasure_signLaw {θ : ℝ} (h : θ ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (signLaw θ) := by
  constructor
  rw [signLaw]
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [h.1]) (by linarith [h.2]),
    show (1 + θ) / 2 + (1 - θ) / 2 = 1 by ring, ENNReal.ofReal_one]

theorem integral_signLaw {θ : ℝ} (h : θ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ s : ℤˣ, ((s : ℤ) : ℝ) ∂signLaw θ = θ := by
  rw [signLaw, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith [h.1]),
    ENNReal.toReal_ofReal (by linarith [h.2])]
  · simp; ring
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

variable {R : Set ℝ} {m n : ℕ}

/-- The mean of the sign noises lies in `[-1, 1]`. -/
theorem noiseMean_mem (m n : ℕ) (τ : ℝ≥0) : noiseMean m n τ ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨by linarith [Real.sqrt_nonneg (min (τ : ℝ) √(pairClock m n) / √(pairClock m n)),
    show noiseMean m n τ = √(min (τ : ℝ) √(pairClock m n) / √(pairClock m n)) from rfl], ?_⟩
  exact Real.sqrt_le_one.2 (div_le_one_of_le₀ (min_le_right _ _) (Real.sqrt_nonneg _))

theorem noiseMean_zero (m n : ℕ) : noiseMean m n 0 = 0 := by
  simp [noiseMean, Real.sqrt_nonneg]

theorem isProbabilityMeasure_ingredientLaw {θ : ℝ} (h : θ ∈ Set.Icc (-1 : ℝ) 1)
    (ν : Measure R) [IsProbabilityMeasure ν] : IsProbabilityMeasure (ingredientLaw m n θ ν) := by
  have := isProbabilityMeasure_signLaw h
  have := isProbabilityMeasure_signLaw (θ := 0) (by norm_num)
  rw [ingredientLaw]
  infer_instance

theorem measurable_buildRecord : Measurable (buildRecord : Ingredients R m n → Record R m n) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun t => Measurable.prodMk ?_ ?_)
  · have h1 : Measurable fun y : (Fin m → ℤˣ) × ((Fin m → ℤˣ) → ℤˣ) × (Fin n → ℤˣ) =>
        y.2.1 (signWord y.1 y.2.1 y.2.2 t.1) * y.2.2 t := Measurable.of_discrete
    have h2 : Measurable fun z : Ingredients R m n => (z.1, z.2.1, z.2.2.1) := by fun_prop
    exact h1.comp h2
  · fun_prop

theorem isProbabilityMeasure_alternativeLaw (ν : Measure R) [IsProbabilityMeasure ν] (τ : ℝ≥0) :
    IsProbabilityMeasure (alternativeLaw m n ν τ) := by
  have := isProbabilityMeasure_ingredientLaw (m := m) (n := n) (noiseMean_mem m n τ) ν
  rw [alternativeLaw]
  exact (Measure.isProbabilityMeasure_map_iff measurable_buildRecord.aemeasurable).2 this

theorem power_const (ν : Measure R) [IsProbabilityMeasure ν] (a : ℝ) (τ : ℝ≥0) :
    power ν (fun _ : Record R m n => a) τ = a := by
  have := isProbabilityMeasure_alternativeLaw (m := m) (n := n) ν τ
  simp [power]

theorem IsTest.integrable {φ : Record R m n → ℝ} (h : IsTest φ) (Q : Measure (Record R m n))
    [IsProbabilityMeasure Q] : Integrable φ Q :=
  Integrable.of_bound h.1.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h.2 ω).1]; exact (h.2 ω).2)

theorem power_mem {φ : Record R m n → ℝ} (h : IsTest φ) (ν : Measure R) [IsProbabilityMeasure ν]
    (τ : ℝ≥0) : 0 ≤ power ν φ τ ∧ power ν φ τ ≤ 1 := by
  have := isProbabilityMeasure_alternativeLaw (m := m) (n := n) ν τ
  refine ⟨integral_nonneg fun ω => (h.2 ω).1, ?_⟩
  calc power ν φ τ ≤ ∫ _, (1 : ℝ) ∂alternativeLaw m n ν τ :=
        integral_mono (h.integrable _) (integrable_const _) fun ω => (h.2 ω).2
    _ = 1 := by simp

theorem measurable_history (t : Fin n) : Measurable (history t : Record R m n → _) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun s =>
    (measurable_pi_apply s.1).comp measurable_snd)

theorem pastSigma_le (t : Fin n) : pastSigma t ≤ (inferInstance : MeasurableSpace (Record R m n)) :=
  (measurable_history t).comap_le

theorem measurable_signValue (t : Fin n) : Measurable (signValue t : Record R m n → ℝ) := by
  have h1 : Measurable fun s : ℤˣ => ((s : ℤ) : ℝ) := Measurable.of_discrete
  exact h1.comp (measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd))

theorem measurable_priceChange (t : Fin n) : Measurable (priceChange t : Record R m n → ℝ) :=
  (measurable_signValue t).mul
    (measurable_subtype_coe.comp (measurable_snd.comp ((measurable_pi_apply t).comp measurable_snd)))

theorem abs_signValue (t : Fin n) (ω : Record R m n) : |signValue t ω| = 1 := by
  rw [signValue]
  rcases Int.units_eq_one_or (ω.2 t).1 with h | h <;> simp [h]

/-- Under a point mass every conditional expectation is the value at the point. -/
theorem condExp_dirac (t : Fin n) (ω₀ : Record R m n) (f : Record R m n → ℝ) :
    ((Measure.dirac ω₀)[f | pastSigma t]) ω₀ = f ω₀ := by
  have h := integral_condExp (μ := Measure.dirac ω₀) (f := f) (pastSigma_le t)
  rwa [integral_dirac, integral_dirac] at h

/-- A point mass is a null law exactly when `|X_t| ≤ κ |X_t|` at every time, with the drift cap `κ`.
-/
theorem isNullLaw_dirac_iff (ζ : ℝ) (ω₀ : Record R m n) :
    IsNullLaw ζ (Measure.dirac ω₀) ↔
      ∀ t : Fin n, |priceChange t ω₀| ≤ driftCap ζ m n * |priceChange t ω₀| := by
  simp only [IsNullLaw, ae_dirac_eq, eventually_pure, condExp_dirac, Real.sqrt_sq_eq_abs]
  exact ⟨fun h t => (h.2 t).2,
    fun h => ⟨inferInstance, fun t => ⟨integrable_dirac enorm_lt_top, h t⟩⟩⟩

theorem priceChange_ne_zero (hpos : ∀ r ∈ R, 0 < r) (t : Fin n) (ω : Record R m n) :
    priceChange t ω ≠ 0 := by
  refine mul_ne_zero ?_ (hpos _ (ω.2 t).2.2).ne'
  rw [signValue]
  exact_mod_cast (Units.ne_zero (ω.2 t).1)

theorem driftCap_one_two (ζ : ℝ) : driftCap ζ 1 2 = ζ / √(1 / 2) := by
  rw [driftCap, pairClock]; norm_num

/-- In the generated record, the word used at each time is the word of the last `m` signs. -/
theorem signWord_eq (z : Ingredients R m n) (t : ℕ) (ht : t ≤ n) (k : Fin m) :
    signWord z.1 z.2.1 z.2.2.1 t k =
      if h : t + k.1 < m then z.1 ⟨t + k.1, h⟩
      else ((buildRecord z).2 ⟨t + k.1 - m, by omega⟩).1 := by
  induction t generalizing k with
  | zero => simp [signWord]
  | succ t ih =>
    have ht' : t < n := ht
    rw [signWord, dite_eq_left ht', shiftWord]
    by_cases h1 : k.1 + 1 < m
    · rw [dite_eq_left h1, ih (by omega)]
      have e : t + (k.1 + 1) = t + 1 + k.1 := by omega
      simp only [e]
    · rw [dite_eq_right h1, dite_eq_right (by omega)]
      have e : (⟨t + 1 + k.1 - m, by omega⟩ : Fin n) = ⟨t, ht'⟩ := Fin.ext (by simp; omega)
      rw [e]
      rfl

/-- The word that generates the sign at time `t` is the current word of the record. -/
theorem signWord_eq_recordWord (z : Ingredients R m n) (t : Fin n) :
    signWord z.1 z.2.1 z.2.2.1 t.1 = recordWord (buildRecord z) t := by
  funext k
  rw [signWord_eq z t.1 t.2.le k, recordWord, lineSign]
  split_ifs with h h'
  · rfl
  · rfl
  · omega

end ConditionalDriftTestPower
