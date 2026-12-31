/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClockBasics
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The total mass of the channel clocks

The second moment of the difference of two independent Poisson variables gives the sum of all channel
clock densities, so `dA` is a probability measure.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Wiener

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

theorem hasSum_poisson_one (r : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (n.factorial : ℝ) * n) r := by
  have h := ((NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r) * r))
  rw [← Real.exp_eq_exp_ℝ, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul] at h
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  refine h.congr_fun fun n => ?_
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem hasSum_poisson_two (r : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (n.factorial : ℝ) * (n * (n - 1))) (r ^ 2) := by
  have h := ((NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r) * r ^ 2))
  rw [← Real.exp_eq_exp_ℝ, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul] at h
  refine (hasSum_nat_add_iff' 2).1 ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
    Nat.cast_one, zero_mul, mul_zero, sub_self, add_zero, sub_zero]
  refine h.congr_fun fun n => ?_
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem integrable_poisson_one (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa using (hasSum_poisson_one r).summable

theorem integral_poisson_one (r : ℝ≥0) : ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = r := by
  rw [integral_poissonMeasure]
  exact (hasSum_poisson_one r).tsum_eq

theorem hasSum_poisson_sq (r : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (n.factorial : ℝ) * (n : ℝ) ^ 2) (r ^ 2 + r) := by
  refine ((hasSum_poisson_two r).add (hasSum_poisson_one r)).congr_fun fun n => ?_
  ring

theorem integrable_poisson_sq (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa using (hasSum_poisson_sq r).summable

theorem integral_poisson_sq (r : ℝ≥0) : ∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure r = r ^ 2 + r := by
  rw [integral_poissonMeasure]
  exact (hasSum_poisson_sq r).tsum_eq

theorem integrable_diff_sq (r : ℝ≥0) :
    Integrable (fun a : ℕ × ℕ => ((a.1 : ℝ) - a.2) ^ 2)
      ((poissonMeasure r).prod (poissonMeasure r)) := by
  have h1 := (integrable_poisson_sq r).comp_fst (poissonMeasure r)
  have h2 := (integrable_poisson_sq r).comp_snd (poissonMeasure r)
  have h3 := ((integrable_poisson_one r).mul_prod (integrable_poisson_one r)).const_mul 2
  refine ((h1.sub h3).add h2).congr (ae_of_all _ fun a => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem integral_diff_sq (r : ℝ≥0) :
    ∫ a : ℕ × ℕ, ((a.1 : ℝ) - a.2) ^ 2 ∂(poissonMeasure r).prod (poissonMeasure r) = 2 * r := by
  have h1 := (integrable_poisson_sq r).comp_fst (poissonMeasure r)
  have h2 := (integrable_poisson_sq r).comp_snd (poissonMeasure r)
  have h3 := ((integrable_poisson_one r).mul_prod (integrable_poisson_one r)).const_mul 2
  have e : ∀ a : ℕ × ℕ, ((a.1 : ℝ) - a.2) ^ 2 =
      ((a.1 : ℝ) ^ 2 - 2 * ((a.1 : ℝ) * a.2)) + (a.2 : ℝ) ^ 2 := fun a => by ring
  have i1 : ∫ a : ℕ × ℕ, (a.1 : ℝ) ^ 2 ∂(poissonMeasure r).prod (poissonMeasure r) = r ^ 2 + r := by
    rw [integral_fun_fst (fun n : ℕ => (n : ℝ) ^ 2), integral_poisson_sq]
    simp
  have i2 : ∫ a : ℕ × ℕ, (a.2 : ℝ) ^ 2 ∂(poissonMeasure r).prod (poissonMeasure r) = r ^ 2 + r := by
    rw [integral_fun_snd (fun n : ℕ => (n : ℝ) ^ 2), integral_poisson_sq]
    simp
  simp only [e]
  have j1 := integral_add (h1.sub h3) h2
  simp only [Pi.sub_apply] at j1
  rw [j1, integral_sub h1 h3, integral_const_mul,
    integral_prod_mul (fun n : ℕ => (n : ℝ)) (fun n : ℕ => (n : ℝ)), integral_poisson_one, i1, i2]
  ring

/-- The numbers `j² Pr(|U_y| = j)` sum to `y`. -/
theorem tsum_skellam (y : ℝ≥0) :
    ∑' j : ℕ, ENNReal.ofReal ((j : ℝ) ^ 2 * skellamProb y j) = y := by
  set μ := (poissonMeasure (y / 2)).prod (poissonMeasure (y / 2)) with hμ
  let φ : ℕ × ℕ → ℕ := fun a => ((a.1 : ℤ) - (a.2 : ℤ)).natAbs
  have h1 : ∫⁻ a, ENNReal.ofReal (((φ a : ℕ) : ℝ) ^ 2) ∂μ = y := by
    have e : ∀ a, ((φ a : ℕ) : ℝ) ^ 2 = ((a.1 : ℝ) - a.2) ^ 2 := fun a => by
      have : ((φ a : ℕ) : ℝ) = |((a.1 : ℝ) - a.2)| := by
        simp only [φ, Nat.cast_natAbs]
        push_cast
        rfl
      rw [this, sq_abs]
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_diff_sq _)
      (ae_of_all _ fun a => sq_nonneg _), integral_diff_sq]
    push_cast
    rw [mul_div_cancel₀ _ (two_ne_zero), ENNReal.ofReal_coe_nnreal]
  rw [← h1, ← lintegral_map (f := fun j : ℕ => ENNReal.ofReal ((j : ℝ) ^ 2)) (g := φ)
    (Measurable.of_discrete) Measurable.of_discrete, lintegral_countable']
  refine tsum_congr fun j => ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), Measure.map_apply Measurable.of_discrete
    (measurableSet_singleton j), skellamProb, ofReal_measureReal]
  congr 2
  ext a
  simp only [φ, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  rw [Int.abs_eq_natAbs]
  exact (Nat.cast_inj (R := ℤ))

variable {lam : ℝ≥0∞}

/-- For `0 < λ < ∞` and `x ≥ 0` the clock densities of all channels sum to `2 x`. -/
theorem tsum_clockDensity (h0 : lam ≠ 0) (h1 : lam ≠ ⊤) {x : ℝ} (hx : 0 ≤ x) :
    ∑' j : Channel lam, ENNReal.ofReal (clockDensity lam j.1 x) = ENNReal.ofReal (2 * x) := by
  have hn : ¬(lam = 0 ∨ lam = ⊤) := by tauto
  have hpos : 0 < lam.toReal := ENNReal.toReal_pos h0 h1
  have e : ∀ j : ℕ, ENNReal.ofReal (clockDensity lam j x) = ENNReal.ofReal (2 / lam.toReal) *
      ENNReal.ofReal ((j : ℝ) ^ 2 * skellamProb (lam.toNNReal * x.toNNReal) j) := fun j => by
    rw [← ENNReal.ofReal_mul (by positivity), clockDensity, ite_eq_right hn]
    congr 1
    ring
  have hs : ∑' j : Channel lam, ENNReal.ofReal (clockDensity lam j.1 x) =
      ∑' j : ℕ, ENNReal.ofReal (clockDensity lam j x) := by
    refine tsum_subtype_eq_of_support_subset (s := {j : ℕ | 1 ≤ j ∧ (lam = 0 ∨ lam = ⊤ → j = 1)})
      (f := fun j : ℕ => ENNReal.ofReal (clockDensity lam j x)) fun j hj => ⟨?_, fun h => (hn h).elim⟩
    by_contra hj0
    have : j = 0 := by omega
    subst this
    exact hj (by simp [clockDensity, ite_eq_right hn])
  rw [hs]
  simp only [e]
  rw [ENNReal.tsum_mul_left, tsum_skellam, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [Real.coe_toNNReal x hx]
  field_simp

theorem lintegral_two_mul : ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (2 * x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  · exact (Continuous.integrableOn_Icc (by fun_prop))
  · refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_)
    exact mul_nonneg zero_le_two hx.1

theorem channelMass (j : Channel lam) : (((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      fun x => ENNReal.ofReal (clockDensity lam j x)).map (Prod.mk j)) Set.univ =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (clockDensity lam j x) := by
  rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem clockMeasure_univ (h0 : lam ≠ 0) (h1 : lam ≠ ⊤) : clockMeasure lam Set.univ = 1 := by
  rw [clockMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_congr channelMass,
    ← lintegral_two_mul, ← lintegral_tsum (f := fun (j : Channel lam) (x : ℝ) =>
      ENNReal.ofReal (clockDensity lam j.1 x))
      fun j => (measurable_clockDensity lam j.1).ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_)
  exact tsum_clockDensity h0 h1 hx.1

/-- The measure `dA` has total mass one. -/
theorem isProbabilityMeasure_clock (lam : ℝ≥0∞) : IsProbabilityMeasure (clockMeasure lam) := by
  by_cases h : lam = 0 ∨ lam = ⊤
  · exact isProbabilityMeasure_clockMeasure_endpoint h
  · exact ⟨clockMeasure_univ (fun h' => h (Or.inl h')) fun h' => h (Or.inr h')⟩

/-- The measure of one channel and one time interval is the increment of the clock. -/
theorem clockMeasure_Ioc (j : Channel lam) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    clockMeasure lam ({j} ×ˢ Set.Ioc s t) =
      ENNReal.ofReal ((clock lam j.1 t : ℝ) - clock lam j.1 s) := by
  have hm : MeasurableSet (({j} : Set (Channel lam)) ×ˢ Set.Ioc s t) :=
    (measurableSet_singleton _).prod measurableSet_Ioc
  have hsub : Set.Ioc s t ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hs.trans hx.1.le, hx.2.trans ht⟩
  rw [clockMeasure, Measure.sum_apply _ hm, tsum_eq_single j]
  · rw [Measure.map_apply measurable_prodMk_left hm]
    have : Prod.mk j ⁻¹' (({j} : Set (Channel lam)) ×ˢ Set.Ioc s t) = Set.Ioc s t := by
      ext; simp
    rw [this, withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.2 hsub,
      clock_sub lam j.1 hs hst ht, intervalIntegral.integral_of_le hst,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1
        (intervalIntegrable_clockDensity lam j.1 ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩)
    · exact (ae_restrict_iff' measurableSet_Ioc).2
        (ae_of_all _ fun x hx => clockDensity_nonneg lam j.1 (hs.trans hx.1.le))
  · intro k hk
    rw [Measure.map_apply measurable_prodMk_left hm]
    have : Prod.mk k ⁻¹' (({j} : Set (Channel lam)) ×ˢ Set.Ioc s t) = ∅ := by
      ext; simp [hk]
    rw [this, measure_empty]

/-- The measure `dA` lives on times in `(0, 1]`. -/
theorem clockMeasure_time : ∀ᵐ z ∂clockMeasure lam, z.2 ∈ Set.Ioc (0 : ℝ) 1 := by
  have hm : MeasurableSet {z : Channel lam × ℝ | z.2 ∈ Set.Ioc (0 : ℝ) 1} :=
    measurable_snd measurableSet_Ioc
  rw [clockMeasure, Measure.ae_sum_iff' hm]
  intro j
  refine (ae_map_iff measurable_prodMk_left.aemeasurable hm).2 ?_
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx0 hx
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩

end ConditionalDriftTestPower.Wiener
