/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Normal
public import Mathlib.Probability.Moments.ComplexMGF

/-!
# Normal tails from exponential moments, and a form of Fatou's lemma
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The normal law is symmetric. -/
theorem normalCDF_neg (x : ℝ) : normalCDF (-x) = 1 - normalCDF x := by
  have h1 : gaussianReal 0 1 = (gaussianReal 0 1).map fun y => -y := by
    rw [gaussianReal_map_neg]; simp
  have h2 : normalCDF (-x) = (gaussianReal 0 1).real (Set.Ici x) := by
    rw [normalCDF_eq, h1, map_measureReal_apply measurable_neg measurableSet_Iic, ← h1]
    congr 1
    ext y
    simp
  have h3 : (gaussianReal 0 1).real (Set.Ici x) = (gaussianReal 0 1).real (Set.Ioi x) := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measureReal_congr Ioi_ae_eq_Ici.symm
  rw [h2, h3, normalCDF_eq, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

theorem normalQuantile_one_sub {b : ℝ} (hb : 0 < b ∧ b < 1) :
    normalQuantile (1 - b) = -normalQuantile b := by
  have h : 1 - b = normalCDF (-normalQuantile b) := by
    rw [normalCDF_neg, normalCDF_normalQuantile hb.1 hb.2]
  rw [h, normalQuantile_normalCDF]

/-- The upper tail of a standard normal variable. -/
theorem normal_tail {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (q : ℝ) :
    P.real {ω | q < X ω} = 1 - normalCDF q := by
  have h1 : P.real {ω | q < X ω} = (gaussianReal 0 1).real (Set.Ioi q) := by
    rw [← hX.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi]
    rfl
  rw [h1, normalCDF_eq, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

/-- The exponential moments determine a standard normal law. -/
theorem hasLaw_of_mgf [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (h : ∀ θ : ℝ, ∫ ω, Real.exp (θ * X ω) ∂P = Real.exp (θ ^ 2 / 2)) :
    HasLaw X (gaussianReal 0 1) P := by
  refine ⟨hX, ?_⟩
  have hm : mgf X P = mgf id (gaussianReal 0 1) := by
    ext θ
    rw [mgf_id_gaussianReal, mgf, h θ]
    simp
  have hu : integrableExpSet X P = Set.univ := by
    rw [integrableExpSet_eq_of_mgf hm, integrableExpSet_id_gaussianReal]
  have := Measure.ext_of_complexMGF_eq (μ := P) (μ' := gaussianReal 0 1) hX aemeasurable_id
    (funext fun z => eqOn_complexMGF_of_mgf hm (by simp [hu]))
  simpa using this

/-- If a density `Z` gives `Y` the exponential moments of a standard normal variable, then it gives
`Y` the upper tails of a standard normal variable. -/
theorem integral_tail_of_mgf {Z Y : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z P)
    (hY : AEMeasurable Y P)
    (h : ∀ θ : ℝ, ∫ ω, Real.exp (θ * Y ω) * Z ω ∂P = Real.exp (θ ^ 2 / 2)) (q : ℝ) :
    ∫ ω, {ω | q < Y ω}.indicator (fun _ => 1) ω * Z ω ∂P = 1 - normalCDF q := by
  have h1 : ∫ ω, Z ω ∂P = 1 := by simpa using h 0
  set Q := P.withDensity fun ω => ENNReal.ofReal (Z ω) with hQ
  have hQp : IsProbabilityMeasure Q := by
    constructor
    rw [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZi (ae_of_all _ hZ0), h1, ENNReal.ofReal_one]
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hi : ∀ F : Ω → ℝ, ∫ ω, F ω ∂Q = ∫ ω, F ω * Z ω ∂P := by
    intro F
    rw [hQ, integral_withDensity_eq_integral_toReal_smul₀ hZi.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hZ0 ω), mul_comm]
  have hl := hasLaw_of_mgf (P := Q) (hY.mono_ac hac) fun θ => by rw [hi, h]
  rw [← hi, ← normal_tail hl q]
  have hm : NullMeasurableSet {ω | q < Y ω} Q :=
    (hY.mono_ac hac).nullMeasurableSet_preimage measurableSet_Ioi
  rw [integral_indicator₀ hm]
  simp

/-- A form of Fatou's lemma for real functions. -/
theorem integral_le_of_ae_tendsto {F : Ω → ℝ} {G : ℕ → Ω → ℝ} {b : ℝ} (hF0 : ∀ ω, 0 ≤ F ω)
    (hF : AEStronglyMeasurable F P) (hG0 : ∀ k ω, 0 ≤ G k ω) (hG : ∀ k, Integrable (G k) P)
    (hb : ∀ k, ∫ ω, G k ω ∂P ≤ b)
    (h : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ k in atTop, F ω - ε ≤ G k ω) : ∫ ω, F ω ∂P ≤ b := by
  have hb0 : 0 ≤ b := (integral_nonneg (hG0 0)).trans (hb 0)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hF]
  refine ENNReal.toReal_le_of_le_ofReal hb0 ?_
  calc ∫⁻ ω, ENNReal.ofReal (F ω) ∂P
      ≤ ∫⁻ ω, liminf (fun k => ENNReal.ofReal (G k ω)) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [h] with ω hω
        refine le_of_tendsto (f := fun ε : ℝ => ENNReal.ofReal (F ω - ε)) (x := 𝓝[>] 0) ?_ ?_
        · have : Tendsto (fun ε : ℝ => F ω - ε) (𝓝[>] 0) (𝓝 (F ω)) := by
            have : Continuous fun ε : ℝ => F ω - ε := by fun_prop
            simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
          exact ENNReal.tendsto_ofReal this
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact le_liminf_of_le (by isBoundedDefault)
            ((hω ε hε).mono fun k hk => ENNReal.ofReal_le_ofReal hk)
    _ ≤ liminf (fun k => ∫⁻ ω, ENNReal.ofReal (G k ω) ∂P) atTop :=
        lintegral_liminf_le' fun k => (hG k).aemeasurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal b := by
        refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
        obtain ⟨k, hk⟩ := hc.exists
        refine hk.trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hG k) (ae_of_all _ (hG0 k))]
        exact ENNReal.ofReal_le_ofReal (hb k)

end ConditionalDriftTestPower.Filters
