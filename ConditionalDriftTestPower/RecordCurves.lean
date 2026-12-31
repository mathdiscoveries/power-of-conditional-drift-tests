/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Kernels
public import ConditionalDriftTestPower.Eval

/-!
# Power curves of tests on the record
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {R : Set ℝ} {m n : ℕ}

theorem continuous_mixLik (ω : Record R m n) :
    Continuous fun τ : ℝ≥0 => mixLik (noiseMean m n τ) ω := by
  have h1 : Continuous fun τ : ℝ≥0 => noiseMean m n τ := by
    unfold noiseMean
    fun_prop
  have h2 : Continuous fun θ : ℝ => mixLik θ ω := by
    unfold mixLik
    simp only [integral_fintype Integrable.of_finite]
    unfold hiddenLik
    fun_prop
  exact h2.comp h1

/-- The likelihood is at most `2^n`. -/
theorem abs_mixLik_le (τ : ℝ≥0) (ω : Record R m n) : |mixLik (noiseMean m n τ) ω| ≤ 2 ^ n := by
  have hθ := noiseMean_mem_Icc m n τ
  rw [mixLik_eq_prod_drift hθ, Finset.abs_prod]
  calc _ ≤ ∏ _t ∈ Finset.range n, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ => by
          have h1 : |drift (noiseMean m n τ) t ω * sgn ω (t + m)| ≤ 1 := by
            rw [abs_mul, abs_sgn, mul_one]; exact (abs_drift_le hθ t ω).trans hθ.2
          calc _ ≤ |(1 : ℝ)| + |drift (noiseMean m n τ) t ω * sgn ω (t + m)| := abs_add_le _ _
            _ ≤ 2 := by rw [abs_one]; linarith
    _ = 2 ^ n := by simp

theorem continuous_power (ν : Measure R) [IsProbabilityMeasure ν] {φ : Record R m n → ℝ}
    (hφ : IsTest φ) : Continuous fun τ : ℝ≥0 => power ν φ τ := by
  have fφ : Fine φ := ⟨hφ.1, 1, fun ω => abs_le.2 ⟨by linarith [(hφ.2 ω).1], (hφ.2 ω).2⟩⟩
  simp only [power_eq_mixLik ν fφ]
  refine continuous_of_dominated (bound := fun _ => 2 ^ n) (fun τ => ?_) (fun τ => ae_of_all _ fun ω => ?_)
    (integrable_const _) (ae_of_all _ fun ω => (continuous_mixLik ω).mul continuous_const)
  · exact ((fine_mixLik _ measurable_id).mul fφ).1.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.2 ω).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hφ.2 ω).2).trans (abs_mixLik_le τ ω)

/-- The power curve of a test. -/
noncomputable def powerCurve (ν : Measure R) [IsProbabilityMeasure ν] {φ : Record R m n → ℝ}
    (hφ : IsTest φ) : C(ℝ≥0, ℝ) := ⟨fun τ => power ν φ τ, continuous_power ν hφ⟩

theorem recordCurves_subset (α ζ : ℝ) (ν : Measure R) [IsProbabilityMeasure ν] :
    recordCurves α ζ m n ν ⊆ curveSpace := by
  rintro p ⟨φ, hφ, h⟩ τ
  rw [h]
  exact power_mem hφ.1 ν τ

/-- **Record power curves are curves.** For every design, every `α` and every `ζ`, the power of each
level-`α` test, as a function of `τ ∈ [0, ∞)`, is a continuous function with values in `[0, 1]` and
belongs to `𝒜_N`. Every member of `𝒜_N` has values in `[0, 1]`. -/
theorem record_power_curves (d : WordDesign) (α ζ : ℝ) :
    d.curves α ζ ⊆ curveSpace ∧
      ∀ φ : Record d.radii d.m d.n → ℝ, IsLevelTest α ζ φ →
        ∃ p ∈ d.curves α ζ, ∀ τ, p τ = power d.law φ τ := by
  have := d.prob
  exact ⟨recordCurves_subset α ζ d.law,
    fun φ hφ => ⟨powerCurve d.law hφ.1, ⟨φ, hφ, fun _ => rfl⟩, fun _ => rfl⟩⟩

end ConditionalDriftTestPower
