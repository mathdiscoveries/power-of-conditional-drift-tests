/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersEnvelope
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The optimal shift at intermediate density
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {lam : ℝ≥0∞}

/-- Expectations of functions of `|X - Y|` as sums over the values. -/
theorem lintegral_abs_diff (y : ℝ≥0) (F : ℕ → ℝ≥0∞) :
    ∫⁻ a : ℕ × ℕ, F ((a.1 : ℤ) - (a.2 : ℤ)).natAbs
        ∂((poissonMeasure (y / 2)).prod (poissonMeasure (y / 2))) =
      ∑' n : ℕ, F n * ENNReal.ofReal (skellamProb y n) := by
  have hD : Measurable fun a : ℕ × ℕ => ((a.1 : ℤ) - (a.2 : ℤ)).natAbs := Measurable.of_discrete
  rw [← lintegral_map (f := F) Measurable.of_discrete hD, lintegral_countable']
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply hD (measurableSet_singleton n), skellamProb, ofReal_measureReal]
  congr 2
  ext a
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

theorem residual_scaled {ζ : ℝ} (hlam : 0 < lam) (hlam' : lam < ⊤) (ρ : ℝ) (τ : ℝ≥0)
    (j : Channel lam) :
    (j.1 : ℝ) ^ 2 * residual ζ lam ρ τ j ^ 2 = max (ρ * τ * (j.1 : ℝ) - ζ) 0 ^ 2 := by
  have hj : (0 : ℝ) < j.1 := by exact_mod_cast j.2.1
  rw [← mul_pow, residual, mul_max_of_nonneg _ _ hj.le, driftBound, ite_eq_right hlam.ne',
    ite_eq_right hlam'.ne, mul_zero]
  congr 2
  field_simp

theorem lintegral_clockMeasure {G : Channel lam → ℝ≥0∞} :
    ∫⁻ z, G z.1 ∂clockMeasure lam = ∫⁻ x in Set.Icc (0 : ℝ) 1,
      ∑' j : Channel lam, ENNReal.ofReal (clockDensity lam j.1 x) * G j := by
  have hm : Measurable fun z : Channel lam × ℝ => G z.1 :=
    (Measurable.of_discrete (f := G)).comp measurable_fst
  have hd := fun j : Channel lam => (measurable_clockDensity lam j.1).ennreal_ofReal
  rw [clockMeasure, lintegral_sum_measure,
    lintegral_tsum fun j => ((hd j).mul_const (G j)).aemeasurable]
  refine tsum_congr fun j => ?_
  rw [lintegral_map hm measurable_prodMk_left]
  exact lintegral_withDensity_eq_lintegral_mul (g := fun _ => G j) _ (hd j) measurable_const

theorem ofReal_driftShift_sq (ζ : ℝ) (ρ : ℝ) (τ : ℝ≥0) :
    ENNReal.ofReal (driftShift ζ lam ρ τ ^ 2) = ∫⁻ x in Set.Icc (0 : ℝ) 1,
      ∑' j : Channel lam, ENNReal.ofReal (clockDensity lam j.1 x) *
        ENNReal.ofReal (residual ζ lam ρ τ j ^ 2) := by
  rw [driftShift_sq, ofReal_integral_eq_lintegral_ofReal (memLp_residual ζ ρ τ).integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_clockMeasure (G := fun j => ENNReal.ofReal (residual ζ lam ρ τ j ^ 2))

/-- The value of `‖(ρ τ - c)₊‖²` for `0 < λ < ∞` and `ζ > 0`. -/
theorem driftShift_interior {ζ : ℝ} (hζ : 0 < ζ) (hlam : 0 < lam)
    (hlam' : lam < ⊤) (ρ : ℝ) (τ : ℝ≥0) :
    driftShift ζ lam ρ τ ^ 2 = 2 / lam.toReal * ∫ x in (0 : ℝ)..1,
      ∫ a : ℕ × ℕ, max (ρ * τ * |(a.1 : ℝ) - (a.2 : ℝ)| - ζ) 0 ^ 2
        ∂((poissonMeasure (lam.toNNReal * x.toNNReal / 2)).prod
          (poissonMeasure (lam.toNNReal * x.toNNReal / 2))) := by
  have hl : 0 < lam.toReal := ENNReal.toReal_pos hlam.ne' hlam'.ne
  set F : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (max (ρ * τ * (n : ℝ) - ζ) 0 ^ 2) with hF
  set I : ℝ → ℝ≥0∞ := fun x =>
    ∑' n : ℕ, F n * ENNReal.ofReal (skellamProb (lam.toNNReal * x.toNNReal) n) with hI
  have hIm : Measurable I := Measurable.tsum fun n =>
    (((measurable_skellamProb n).comp (by fun_prop)).ennreal_ofReal).const_mul _
  have hA : ∀ x : ℝ, ∫ a : ℕ × ℕ, max (ρ * τ * |(a.1 : ℝ) - (a.2 : ℝ)| - ζ) 0 ^ 2
      ∂((poissonMeasure (lam.toNNReal * x.toNNReal / 2)).prod
        (poissonMeasure (lam.toNNReal * x.toNNReal / 2))) = (I x).toReal := by
    intro x
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      Measurable.of_discrete.aestronglyMeasurable, hI]
    simp only
    rw [← lintegral_abs_diff]
    congr 1
    refine lintegral_congr fun a => ?_
    simp only [hF]
    congr 4
    rw [Nat.cast_natAbs]
    push_cast
    rfl
  have hB : ∀ x : ℝ, ∑' j : Channel lam, ENNReal.ofReal (clockDensity lam j.1 x) *
      ENNReal.ofReal (residual ζ lam ρ τ j ^ 2) = ENNReal.ofReal (2 / lam.toReal) * I x := by
    intro x
    have h1 : ∑' j : Channel lam, F j.1 *
        ENNReal.ofReal (skellamProb (lam.toNNReal * x.toNNReal) j.1) = I x := by
      refine Subtype.val_injective.tsum_eq (f := fun n : ℕ => F n *
        ENNReal.ofReal (skellamProb (lam.toNNReal * x.toNNReal) n)) fun n hn => ?_
      have hn0 : n ≠ 0 := by
        rintro rfl
        refine hn ?_
        have : max (ρ * τ * ((0 : ℕ) : ℝ) - ζ) 0 = 0 := by
          rw [Nat.cast_zero, mul_zero, zero_sub]; exact max_eq_right (by linarith)
        simp only [hF, this]
        simp
      exact ⟨⟨n, Nat.pos_of_ne_zero hn0, fun h => absurd h (not_or.2 ⟨hlam.ne', hlam'.ne⟩)⟩, rfl⟩
    rw [← h1, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    have h2 : 0 ≤ skellamProb (lam.toNNReal * x.toNNReal) j.1 := measureReal_nonneg
    rw [hF]
    simp only
    rw [← residual_scaled hlam hlam', clockDensity, ite_eq_right (not_or.2 ⟨hlam.ne', hlam'.ne⟩),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hC : ENNReal.ofReal (driftShift ζ lam ρ τ ^ 2) =
      ENNReal.ofReal (2 / lam.toReal) * ∫⁻ x in Set.Icc (0 : ℝ) 1, I x := by
    rw [ofReal_driftShift_sq, ← lintegral_const_mul _ hIm]
    exact lintegral_congr hB
  have h2l : ENNReal.ofReal (2 / lam.toReal) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hfin : ∫⁻ x in Set.Icc (0 : ℝ) 1, I x ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top h2l] at hC
    exact ENNReal.ofReal_ne_top hC
  have hD : ∫ x in (0 : ℝ)..1, (I x).toReal = (∫⁻ x in Set.Icc (0 : ℝ) 1, I x).toReal := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      integral_toReal hIm.aemeasurable (ae_lt_top hIm hfin)]
  simp only [hA]
  rw [hD, ← ENNReal.toReal_ofReal (sq_nonneg (driftShift ζ lam ρ τ)), hC, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

end ConditionalDriftTestPower.Filters
