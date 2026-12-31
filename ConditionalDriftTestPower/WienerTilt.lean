/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.WienerIso
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Exponential tilts of a Gaussian isometry

For a linear isometry `I` into centered Gaussian variables, the density `exp(I h - ‖h‖² / 2)` shifts
every `I g` by the inner product of `g` and `h`.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Wiener

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {I : H →ₗᵢ[ℝ] Lp ℝ 2 P}

omit [IsProbabilityMeasure P] in
theorem aemeasurable_Lp (Y : Lp ℝ 2 P) : AEMeasurable Y P := (Lp.aestronglyMeasurable Y).aemeasurable

omit [IsProbabilityMeasure P] in
theorem integrable_exp_isometry (hI : ∀ g, P.map (I g) = gaussianReal 0 (‖g‖₊ ^ 2)) (g : H) :
    Integrable (fun ω => Real.exp (I g ω)) P := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := ‖g‖₊ ^ 2) 1
  rw [← hI g] at h
  simpa [Function.comp_def] using h.comp_aemeasurable (aemeasurable_Lp (I g))

omit [IsProbabilityMeasure P] in
theorem integral_exp_isometry (hI : ∀ g, P.map (I g) = gaussianReal 0 (‖g‖₊ ^ 2)) (g : H) :
    ∫ ω, Real.exp (I g ω) ∂P = Real.exp (‖g‖ ^ 2 / 2) := by
  have h := mgf_gaussianReal (X := I g) (p := P) (μ := 0) (v := ‖g‖₊ ^ 2)
    ⟨aemeasurable_Lp (I g), hI g⟩ 1
  simpa [mgf] using h

/-- The tilt of `P` by `h`: the measure with density `exp (I h - ‖h‖² / 2)` relative to `P`. -/
noncomputable def tilt (I : H →ₗᵢ[ℝ] Lp ℝ 2 P) (h : H) : Measure Ω :=
  P.withDensity fun ω => ENNReal.ofReal (Real.exp (I h ω - ‖h‖ ^ 2 / 2))

omit [IsProbabilityMeasure P] in
theorem integrable_tiltDensity (hI : ∀ g, P.map (I g) = gaussianReal 0 (‖g‖₊ ^ 2)) (h : H) :
    Integrable (fun ω => Real.exp (I h ω - ‖h‖ ^ 2 / 2)) P := by
  simp only [sub_eq_add_neg, Real.exp_add]
  exact (integrable_exp_isometry hI h).mul_const _

omit [IsProbabilityMeasure P] in
theorem isProbabilityMeasure_tilt (hI : ∀ g, P.map (I g) = gaussianReal 0 (‖g‖₊ ^ 2)) (h : H) :
    IsProbabilityMeasure (tilt I h) := by
  constructor
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_tiltDensity hI h)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  simp only [sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, integral_exp_isometry hI, ← Real.exp_add]
  simp

omit [IsProbabilityMeasure P] in
theorem integral_tilt (h : H) (F : Ω → ℝ) :
    ∫ ω, F ω ∂tilt I h = ∫ ω, F ω * Real.exp (I h ω - ‖h‖ ^ 2 / 2) ∂P := by
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (I h ω - ‖h‖ ^ 2 / 2))) P :=
    (Real.measurable_exp.comp_aemeasurable ((aemeasurable_Lp (I h)).sub_const _)).ennreal_ofReal
  rw [tilt, integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]

omit [IsProbabilityMeasure P] in
theorem mgf_tilt (hI : ∀ g, P.map (I g) = gaussianReal 0 (‖g‖₊ ^ 2)) (u h : H) (t : ℝ) :
    mgf (I u) (tilt I h) t = Real.exp (t * ⟪u, h⟫ + t ^ 2 * ‖u‖ ^ 2 / 2) := by
  rw [mgf, integral_tilt]
  have e : (fun ω => Real.exp (t * I u ω) * Real.exp (I h ω - ‖h‖ ^ 2 / 2)) =ᵐ[P]
      fun ω => Real.exp (I (t • u + h) ω) * Real.exp (-(‖h‖ ^ 2 / 2)) := by
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (t • I u) (I h), Lp.coeFn_smul t (I u)] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [integral_congr_ae e, integral_mul_const, integral_exp_isometry hI, ← Real.exp_add,
    norm_add_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
theorem mgf_shift (hI : ∀ g, P.map (I g) = gaussianReal 0 (‖g‖₊ ^ 2)) (u h : H) (t : ℝ) :
    mgf (fun ω => I u ω + ⟪u, h⟫) P t = Real.exp (t * ⟪u, h⟫ + t ^ 2 * ‖u‖ ^ 2 / 2) := by
  have h1 := mgf_gaussianReal (X := I u) (p := P) (μ := 0) (v := ‖u‖₊ ^ 2)
    ⟨aemeasurable_Lp (I u), hI u⟩ t
  have e : ∀ ω, Real.exp (t * (I u ω + ⟪u, h⟫)) = Real.exp (t * I u ω) * Real.exp (t * ⟪u, h⟫) :=
    fun ω => by rw [mul_add, Real.exp_add]
  simp only [mgf] at h1 ⊢
  simp only [e]
  rw [integral_mul_const, h1, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Under the tilt by `h` the variable `I u` has the law of `I u + ⟪u, h⟫` under `P`. -/
theorem map_tilt (hI : ∀ g, P.map (I g) = gaussianReal 0 (‖g‖₊ ^ 2)) (u h : H) :
    (tilt I h).map (I u) = P.map fun ω => I u ω + ⟪u, h⟫ := by
  have := isProbabilityMeasure_tilt hI h
  have hac : tilt I h ≪ P := withDensity_absolutelyContinuous _ _
  have hmgf : mgf (I u) (tilt I h) = mgf (fun ω => I u ω + ⟪u, h⟫) P :=
    funext fun t => (mgf_tilt hI u h t).trans (mgf_shift hI u h t).symm
  have hs : integrableExpSet (I u) (tilt I h) = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    by_contra hn
    have := mgf_undef hn
    rw [mgf_tilt hI] at this
    exact (Real.exp_pos _).ne' this
  refine Measure.ext_of_complexMGF_eq ((aemeasurable_Lp (I u)).mono_ac hac)
    ((aemeasurable_Lp (I u)).add_const _) (funext fun z => ?_)
  refine eqOn_complexMGF_of_mgf hmgf ?_
  simp [hs]

/-- The joint law of finitely many images under the tilt by `h`. -/
theorem map_tilt_pi (hI : ∀ g, P.map (I g) = gaussianReal 0 (‖g‖₊ ^ 2)) {k : ℕ} (g : Fin k → H)
    (h : H) : (tilt I h).map (fun ω i => I (g i) ω) = P.map fun ω i => I (g i) ω + ⟪g i, h⟫ := by
  have := isProbabilityMeasure_tilt hI h
  have hac : tilt I h ≪ P := withDensity_absolutelyContinuous _ _
  have m1 : AEMeasurable (fun ω i => I (g i) ω) (tilt I h) :=
    AEMeasurable.of_eval fun i => (aemeasurable_Lp (I (g i))).mono_ac hac
  have m2 : AEMeasurable (fun ω i => I (g i) ω + ⟪g i, h⟫) P :=
    AEMeasurable.of_eval fun i => (aemeasurable_Lp (I (g i))).add_const _
  have f1 : IsFiniteMeasure ((tilt I h).map (fun ω i => I (g i) ω)) := inferInstance
  have f2 : IsFiniteMeasure (P.map fun ω i => I (g i) ω + ⟪g i, h⟫) := inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable m1,
    AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable m2]
  let u : H := ∑ i, L (Pi.single i 1) • g i
  have hL : ∀ x : Fin k → ℝ, L x = ∑ i, L (Pi.single i 1) * x i := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : Fin k → ℝ) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hu : (fun ω => L fun i => I (g i) ω) =ᵐ[P] I u := by
    have e : I u = ∑ i, L (Pi.single i 1) • I (g i) := by simp [u]
    rw [e]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => L (Pi.single i 1) • I (g i),
      ae_all_iff.2 fun i => Lp.coeFn_smul (L (Pi.single i 1)) (I (g i))] with ω h1 h2
    rw [h1, hL, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [h2 i]; rfl
  have hc : L (fun i => ⟪g i, h⟫) = ⟪u, h⟫ := by
    rw [hL]
    simp [u, sum_inner, real_inner_smul_left]
  have e1 : (L ∘ fun ω i => I (g i) ω) =ᵐ[tilt I h] I u := hac.ae_le hu
  have e2 : (L ∘ fun ω i => I (g i) ω + ⟪g i, h⟫) =ᵐ[P] fun ω => I u ω + ⟪u, h⟫ := by
    filter_upwards [hu] with ω hω
    rw [← hω, ← hc, ← map_add]
    rfl
  rw [Measure.map_congr e1, Measure.map_congr e2, map_tilt hI]

theorem integral_isometry_tilt (hI : ∀ g, P.map (I g) = gaussianReal 0 (‖g‖₊ ^ 2)) {k : ℕ}
    (g : Fin k → H) (h : H) {G : (Fin k → ℝ) → ℝ} (hG : Measurable G) :
    ∫ ω, G (fun i => I (g i) ω) * Real.exp (I h ω - ‖h‖ ^ 2 / 2) ∂P =
      ∫ ω, G (fun i => I (g i) ω + ⟪g i, h⟫) ∂P := by
  have hac : tilt I h ≪ P := withDensity_absolutelyContinuous _ _
  have m1 : AEMeasurable (fun ω i => I (g i) ω) (tilt I h) :=
    AEMeasurable.of_eval fun i => (aemeasurable_Lp (I (g i))).mono_ac hac
  have m2 : AEMeasurable (fun ω i => I (g i) ω + ⟪g i, h⟫) P :=
    AEMeasurable.of_eval fun i => (aemeasurable_Lp (I (g i))).add_const _
  rw [← integral_tilt h fun ω => G fun i => I (g i) ω,
    ← integral_map m1 hG.aestronglyMeasurable, map_tilt_pi hI,
    integral_map m2 hG.aestronglyMeasurable]

end ConditionalDriftTestPower.Wiener
