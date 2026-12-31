/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksAvg
public import ConditionalDriftTestPower.RecordLaw

/-!
# The signs of the fair record are uniform

Under the fair law the `m + n` signs of the tape are independent fair signs: the mean of any
function of the tape is its average over all sign strings.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks

open MeasureTheory

variable {R : Set ℝ}

namespace Fair

/-- The signs generated from the initial signs, the hidden signs and the noises. -/
def genSigns {m n : ℕ} (a : Fin m → ℤˣ) (H : (Fin m → ℤˣ) → ℤˣ) (E : Fin n → ℤˣ) : Fin n → ℤˣ :=
  fun t => H (signWord a H E t.1) * E t

/-- Noises that generate the same signs also generate the same words. -/
theorem signWord_eq_of_genSigns_eq {m n : ℕ} (a : Fin m → ℤˣ) (H : (Fin m → ℤˣ) → ℤˣ)
    {E E' : Fin n → ℤˣ} (h : genSigns a H E = genSigns a H E') (t : ℕ) :
    signWord a H E t = signWord a H E' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t < n
    · have h1 : H (signWord a H E t) * E ⟨t, ht⟩ = H (signWord a H E' t) * E' ⟨t, ht⟩ :=
        congrFun h ⟨t, ht⟩
      rw [signWord, signWord, dite_eq_left ht, dite_eq_left ht, h1, ih]
    · rw [signWord, signWord, dite_eq_right ht, dite_eq_right ht, ih]

/-- For fixed initial and hidden signs, the noises and the generated signs determine each other. -/
theorem genSigns_bijective {m n : ℕ} (a : Fin m → ℤˣ) (H : (Fin m → ℤˣ) → ℤˣ) :
    Function.Bijective (genSigns (n := n) a H) := by
  refine Finite.injective_iff_bijective.1 fun E E' h => funext fun t => ?_
  have h1 : H (signWord a H E t.1) * E t = H (signWord a H E' t.1) * E' t := congrFun h t
  rw [signWord_eq_of_genSigns_eq a H h t.1] at h1
  exact mul_left_cancel h1

/-- The tape of the generated record is the string of initial signs followed by the generated
signs. -/
theorem lineSign_buildRecord {m n : ℕ} (z : Ingredients R m n) :
    lineSign (buildRecord z) = extend (Fin.append z.1 (genSigns z.1 z.2.1 z.2.2.1)) := by
  funext p
  unfold lineSign extend
  by_cases h : p < m
  · rw [dite_eq_left h, dite_eq_left (by omega)]
    exact (Fin.append_left z.1 (genSigns z.1 z.2.1 z.2.2.1) ⟨p, h⟩).symm
  · rw [dite_eq_right h]
    by_cases h' : p - m < n
    · have hp : p < m + n := by omega
      have e : (⟨p, hp⟩ : Fin (m + n)) = Fin.natAdd m ⟨p - m, h'⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      rw [dite_eq_left h', dite_eq_left hp, e, Fin.append_right]
      rfl
    · rw [dite_eq_right h', dite_eq_right (by omega)]

/-- A fair sign takes each value with probability one half. -/
theorem signLaw_zero_singleton (s : ℤˣ) : signLaw 0 {s} = ENNReal.ofReal (1 / 2) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signLaw]

/-- The mean of a function of `k` independent fair signs is its average over all strings. -/
theorem integral_pi_signLaw (k : ℕ) (g : (Fin k → ℤˣ) → ℝ) :
    ∫ x, g x ∂(Measure.pi fun _ : Fin k => signLaw 0) = (∑ x, g x) / 2 ^ k := by
  have p0 := isProbabilityMeasure_signLaw (θ := 0) (by norm_num)
  have hs : ∀ x : Fin k → ℤˣ,
      (Measure.pi fun _ : Fin k => signLaw 0).real {x} = (2 ^ k)⁻¹ := fun x => by
    rw [measureReal_def, Measure.pi_singleton]
    simp only [signLaw_zero_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow]
    rw [ENNReal.toReal_ofReal (by norm_num), one_div, inv_pow]
  rw [integral_fintype Integrable.of_finite]
  simp only [hs, smul_eq_mul]
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- For fixed initial and hidden signs, the generated signs are uniform. -/
theorem integral_genSigns {m n : ℕ} (a : Fin m → ℤˣ) (H : (Fin m → ℤˣ) → ℤˣ)
    (g : (Fin n → ℤˣ) → ℝ) :
    ∫ E, g (genSigns a H E) ∂(Measure.pi fun _ : Fin n => signLaw 0) = (∑ x, g x) / 2 ^ n := by
  rw [integral_pi_signLaw]
  congr 1
  exact (genSigns_bijective a H).sum_comp g

/-- The mean over the ingredients of a function of the initial and the generated signs. -/
theorem integral_ingredientLaw (m n : ℕ) (ν : Measure R) [IsProbabilityMeasure ν]
    (G : (Fin m → ℤˣ) → (Fin n → ℤˣ) → ℝ) :
    ∫ z, G z.1 (genSigns z.1 z.2.1 z.2.2.1) ∂ingredientLaw m n 0 ν =
      (∑ a, (∑ x, G a x) / 2 ^ n) / 2 ^ m := by
  have p0 := isProbabilityMeasure_signLaw (θ := 0) (by norm_num)
  have hmp : MeasurePreserving (fun z : Ingredients R m n => (z.1, z.2.1, z.2.2.1))
      (ingredientLaw m n 0 ν) ((Measure.pi fun _ => signLaw 0).prod
        ((Measure.pi fun _ => signLaw 0).prod (Measure.pi fun _ => signLaw 0))) :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod measurePreserving_fst)
  have h0 := integral_map (μ := ingredientLaw m n 0 ν) hmp.measurable.aemeasurable
    (f := fun y : (Fin m → ℤˣ) × ((Fin m → ℤˣ) → ℤˣ) × (Fin n → ℤˣ) => G y.1 (genSigns y.1 y.2.1 y.2.2))
    Measurable.of_discrete.aestronglyMeasurable
  rw [hmp.map_eq] at h0
  rw [← h0, integral_prod _ Integrable.of_finite, ← integral_pi_signLaw]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_genSigns a _ (G a)]
  simp

end Fair

/-- Under the fair law, the mean of a function of the tape is its average over all strings of
`m + n` signs. -/
theorem integral_fairLaw (m n : ℕ) (ν : Measure R) [IsProbabilityMeasure ν] (F : (ℕ → ℤˣ) → ℝ) :
    ∫ ω, F (lineSign ω) ∂fairLaw m n ν = ev (m + n) F := by
  have hF : Measurable fun ω : Record R m n => F (lineSign ω) := (fine_lineSign F measurable_id).1
  rw [fairLaw, alternativeLaw_zero, integral_map measurable_buildRecord.aemeasurable
    hF.aestronglyMeasurable]
  simp only [Fair.lineSign_buildRecord]
  rw [Fair.integral_ingredientLaw m n ν fun a x => F (extend (Fin.append a x)), ev,
    ← Finset.sum_div, div_div, ← pow_add, Nat.add_comm n m, ← Fintype.sum_prod_type']
  congr 1
  exact Fintype.sum_equiv (Fin.appendEquiv m n) _ _ fun _ => rfl

end ConditionalDriftTestPower.Clocks
