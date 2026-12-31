/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersBranch

/-!
# Tails of Gaussian integrals under exponential tilts, and the power of a filter
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {ρ : ℝ}

/-- The exponential density of a deterministic square-integrable field `h`. -/
noncomputable def expDensity (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (h : Score × Channel lam × ℝ → ℝ)
    (ω : S.Ω) : ℝ :=
  Real.exp (wint S lam h ω - (∫ z, h z ^ 2 ∂chanMeasure lam) / 2)

theorem integrable_expDensity {h : Score × Channel lam × ℝ → ℝ} (hh : MemLp h 2 (chanMeasure lam)) :
    Integrable (expDensity S lam h) S.P := by
  unfold expDensity
  simp only [Real.exp_sub]
  exact (integrable_exp_wint hh).div_const _

/-- The upper tail of a Gaussian integral of variance `s²` with mean shifted by `c`. -/
theorem tail_wint {g : Score × Channel lam × ℝ → ℝ} (hg : MemLp g 2 (chanMeasure lam)) {s : ℝ}
    (hs : 0 < s) (hgs : ∫ z, g z ^ 2 ∂chanMeasure lam = s ^ 2) (q c : ℝ) :
    S.P.real {ω | q < wint S lam g ω + c} = normalCDF ((c - q) / s) := by
  have h1 := hasLaw_wint (S := S) hg
  rw [hgs] at h1
  have h2 : HasLaw (fun ω => s⁻¹ * wint S lam g ω) (gaussianReal 0 1) S.P := by
    have h3 := gaussianReal_const_mul h1 s⁻¹
    convert h3 using 2
    · simp
    · ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg s)]
      simp only [NNReal.coe_one, NNReal.coe_mk]
      field_simp
  have h4 : {ω | q < wint S lam g ω + c} = {ω | (q - c) / s < s⁻¹ * wint S lam g ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← div_eq_inv_mul, div_lt_div_iff_of_pos_right hs, sub_lt_iff_lt_add]
  rw [h4, normal_tail h2, ← normalCDF_neg]
  congr 1
  ring

/-- The upper tail of a Gaussian integral under the exponential density of a deterministic field. -/
theorem integral_tail_expDensity {g h : Score × Channel lam × ℝ → ℝ}
    (hg : MemLp g 2 (chanMeasure lam)) (hh : MemLp h 2 (chanMeasure lam)) {s : ℝ}
    (hs : 0 < s) (hgs : ∫ z, g z ^ 2 ∂chanMeasure lam = s ^ 2) (q : ℝ) :
    ∫ ω, {ω | q < wint S lam g ω}.indicator (fun _ => 1) ω * expDensity S lam h ω ∂S.P =
      normalCDF ((∫ z, g z * h z ∂chanMeasure lam - q) / s) := by
  have hG : Measurable fun x : Fin 1 → ℝ => (Set.Ioi q).indicator (fun _ => (1 : ℝ)) (x 0) :=
    (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply 0)
  have h1 := integral_wint_tilt (S := S) (g := fun _ : Fin 1 => g) (h := h) (fun _ => hg) hh hG
    ⟨1, fun x => by
      by_cases hx : x 0 ∈ Set.Ioi q
      · rw [Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem hx]; simp⟩
  have h2 : ∀ c : ℝ, (fun ω => (Set.Ioi q).indicator (fun _ => (1 : ℝ)) (wint S lam g ω + c)) =
      {ω | q < wint S lam g ω + c}.indicator fun _ => 1 := fun c => rfl
  rw [← tail_wint (S := S) hg hs hgs]
  refine h1.trans ?_
  rw [h2]
  have hm : NullMeasurableSet {ω | q < wint S lam g ω + ∫ z, g z * h z ∂chanMeasure lam} S.P :=
    ((Lp.aestronglyMeasurable (wint S lam g)).aemeasurable.add_const _).nullMeasurableSet_preimage
      measurableSet_Ioi
  rw [integral_indicator₀ hm]
  simp

theorem altDensity_ae_expDensity (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (τ : ℝ≥0) :
    S.altDensity lam ρ τ =ᵐ[S.P] expDensity S lam (altField lam ρ τ) := by
  refine (altDensity_ae ρ τ).trans (ae_of_all _ fun ω => ?_)
  rw [expDensity, integral_altField_sq hρ]

theorem integral_price_mul_altField {g : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam))
    (ρ : ℝ) (τ : ℝ≥0) :
    ∫ z, pairField g (fun _ => 0) z * altField lam ρ τ z ∂chanMeasure lam =
      ρ * τ * ∫ z, g z ∂clockMeasure lam := by
  rw [altField, integral_pair_mul hg MemLp.zero' (memLp_const _) (memLp_const _)]
  simp only [zero_mul, integral_zero, add_zero]
  rw [integral_mul_const]
  ring

theorem integral_price_sq {g : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam)) :
    ∫ z, pairField g (fun _ => 0) z ^ 2 ∂chanMeasure lam = ∫ z, g z ^ 2 ∂clockMeasure lam := by
  rw [integral_pair_sq hg MemLp.zero']
  simp

/-- The power of the test that rejects for large values of the integral of a unit filter. -/
theorem power_filter (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (ζ : ℝ) {b : ℝ}
    (hb : 0 < b ∧ b < 1) {g : Channel lam × ℝ → ℝ} (hg : IsUnitFilter lam g) (τ : ℝ≥0) :
    ∫ ω, {ω | normalQuantile (1 - b) + filterCost ζ lam g < filterInt S lam g ω}.indicator
      (fun _ => 1) ω * S.altDensity lam ρ τ ω ∂S.P = filterCurve ζ lam ρ b g τ := by
  have h1 := integral_tail_expDensity (S := S) (memLp_pairField hg.1 MemLp.zero')
    (memLp_altField ρ τ) zero_lt_one (by rw [integral_price_sq hg.1, hg.2, one_pow])
    (normalQuantile (1 - b) + filterCost ζ lam g)
  have h2 : ∫ ω, {ω | normalQuantile (1 - b) + filterCost ζ lam g < filterInt S lam g ω}.indicator
      (fun _ => 1) ω * S.altDensity lam ρ τ ω ∂S.P = ∫ ω, {ω | normalQuantile (1 - b) +
        filterCost ζ lam g < filterInt S lam g ω}.indicator
      (fun _ => 1) ω * expDensity S lam (altField lam ρ τ) ω ∂S.P := by
    refine integral_congr_ae ?_
    filter_upwards [altDensity_ae_expDensity (S := S) hρ τ] with ω h
    rw [h]
  rw [h2]
  refine h1.trans ?_
  rw [filterCurve, integral_price_mul_altField hg.1, normalQuantile_one_sub hb, filterCost,
    integral_sub ((hg.1.integrable one_le_two).const_mul _) (integrable_cost ζ hg.1),
    integral_const_mul]
  congr 1
  ring

/-- The rejection region of a filter for any version of its integral. -/
theorem filterReject_ae {ζ b : ℝ} {g : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam))
    {I : S.Ω → ℝ} (hI : S.IsFilterIntegral lam g I) :
    (S.filterReject ζ lam b g I).indicator (fun _ => (1 : ℝ)) =ᵐ[S.P]
      {ω | normalQuantile (1 - b) + filterCost ζ lam g < filterInt S lam g ω}.indicator
        fun _ => 1 := by
  filter_upwards [ae_eq_of_isFilterIntegral hg hI] with ω h
  have : ω ∈ S.filterReject ζ lam b g I ↔
      ω ∈ {ω | normalQuantile (1 - b) + filterCost ζ lam g < filterInt S lam g ω} := by
    show normalQuantile (1 - b) < I ω - filterCost ζ lam g ↔ _
    rw [h, lt_sub_iff_add_lt]
    rfl
  classical
  simp only [Set.indicator_apply, this]

theorem isFeasible_filterReject {ζ : ℝ} (hζ : 0 ≤ ζ) {b : ℝ} (hb : 0 < b ∧ b < 1)
    {g : Channel lam × ℝ → ℝ} (hg : IsUnitFilter lam g) {I : S.Ω → ℝ}
    (hI : S.IsFilterIntegral lam g I) :
    S.IsFeasible b ζ lam ((S.filterReject ζ lam b g I).indicator fun _ => 1) := by
  refine ⟨?_, fun ω => ?_, fun u w hu => ?_⟩
  · refine Measurable.indicator measurable_const ?_
    exact (hI.1.sub_const _) measurableSet_Ioi
  · by_cases h : ω ∈ S.filterReject ζ lam b g I
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  · have h0 := branch_le (S := S) hζ hb (x₀ := 0) ⟨le_rfl, zero_le_one⟩ (E := Set.univ)
      MeasurableSet.univ hg hg (ae_of_all _ fun _ _ => rfl) u w hu
    refine le_trans (le_of_eq (integral_congr_ae ?_)) h0
    filter_upwards [filterReject_ae (ζ := ζ) (b := b) hg.1 hI] with ω h
    rw [h]
    congr 1
    by_cases h' : normalQuantile (1 - b) + filterCost ζ lam g < filterInt S lam g ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | _ < filterInt S lam g ω} from h'), branchTest,
        ite_eq_left (Or.inl ⟨trivial, lt_sub_iff_add_lt.2 h'⟩)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | _ < filterInt S lam g ω} from h'), branchTest,
        ite_eq_right]
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h' (lt_sub_iff_add_lt.1 h)
      · exact h trivial

end ConditionalDriftTestPower.Filters
