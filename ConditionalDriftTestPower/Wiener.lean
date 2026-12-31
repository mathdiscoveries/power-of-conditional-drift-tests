/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.PathDefs
public import ConditionalDriftTestPower.WienerSum
public import ConditionalDriftTestPower.WienerTilt

/-!
# Integrals of deterministic fields
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {ρ : ℝ}

/-- The measure `dA` has total mass one. -/
instance isProbabilityMeasure_clockMeasure (lam : ℝ≥0∞) :
    IsProbabilityMeasure (clockMeasure lam) :=
  Wiener.isProbabilityMeasure_clock lam

theorem memLp_pairField {g h : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam))
    (hh : MemLp h 2 (clockMeasure lam)) : MemLp (pairField g h) 2 (chanMeasure lam) :=
  Wiener.memLp_pair hg hh

theorem integral_chanMeasure {F : Score × Channel lam × ℝ → ℝ} (hF : Integrable F (chanMeasure lam)) :
    ∫ z, F z ∂chanMeasure lam =
      ∫ y, F (.price, y) ∂clockMeasure lam + ∫ y, F (.orth, y) ∂clockMeasure lam :=
  Wiener.integral_chan hF

open scoped Classical in
/-- The integral of a deterministic square-integrable field against both kinds of paths. It is the
value at `g` of the linear isometry that maps the indicator of `{a} × {j} × (0, x]` to the path value
at `x` for `0 ≤ x ≤ 1`, and zero when `g` is not square integrable. -/
noncomputable def wint (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (g : Score × Channel lam × ℝ → ℝ) :
    Lp ℝ 2 S.P :=
  if hg : MemLp g 2 (chanMeasure lam) then Wiener.iso S lam (hg.toLp g) else 0

theorem wint_of_memLp {g : Score × Channel lam × ℝ → ℝ} (hg : MemLp g 2 (chanMeasure lam)) :
    wint S lam g = Wiener.iso S lam (hg.toLp g) := dite_eq_left hg

theorem wint_congr {g h : Score × Channel lam × ℝ → ℝ} (hgh : g =ᵐ[chanMeasure lam] h) :
    wint S lam g = wint S lam h := by
  by_cases hg : MemLp g 2 (chanMeasure lam)
  · rw [wint_of_memLp hg, wint_of_memLp (hg.ae_eq hgh), MemLp.toLp_congr hg (hg.ae_eq hgh) hgh]
  · have hh : ¬MemLp h 2 (chanMeasure lam) := fun hh => hg (hh.ae_eq hgh.symm)
    rw [wint, wint, dite_eq_right hg, dite_eq_right hh]

theorem wint_add {g h : Score × Channel lam × ℝ → ℝ} (hg : MemLp g 2 (chanMeasure lam))
    (hh : MemLp h 2 (chanMeasure lam)) :
    wint S lam (fun z => g z + h z) = wint S lam g + wint S lam h := by
  rw [wint_of_memLp hg, wint_of_memLp hh, ← map_add, ← MemLp.toLp_add hg hh]
  exact wint_of_memLp (hg.add hh)

theorem wint_smul {g : Score × Channel lam × ℝ → ℝ} (hg : MemLp g 2 (chanMeasure lam)) (c : ℝ) :
    wint S lam (fun z => c * g z) = c • wint S lam g := by
  rw [wint_of_memLp hg, ← map_smul, ← MemLp.toLp_const_smul c hg]
  exact wint_of_memLp (hg.const_smul c)

theorem integral_wint_mul_wint {g h : Score × Channel lam × ℝ → ℝ}
    (hg : MemLp g 2 (chanMeasure lam)) (hh : MemLp h 2 (chanMeasure lam)) :
    ∫ ω, wint S lam g ω * wint S lam h ω ∂S.P = ∫ z, g z * h z ∂chanMeasure lam := by
  rw [← inner_toLp_toLp hg hh, ← (Wiener.iso S lam).inner_map_map, ← wint_of_memLp hg,
    ← wint_of_memLp hh, ← inner_toLp_toLp (Lp.memLp _) (Lp.memLp _), Lp.toLp_coeFn, Lp.toLp_coeFn]

theorem hasLaw_wint {g : Score × Channel lam × ℝ → ℝ} (hg : MemLp g 2 (chanMeasure lam)) :
    HasLaw (wint S lam g) (gaussianReal 0 (∫ z, g z ^ 2 ∂chanMeasure lam).toNNReal) S.P := by
  refine ⟨(Lp.aestronglyMeasurable _).aemeasurable, ?_⟩
  rw [wint_of_memLp hg, Wiener.iso_law, ← norm_sq_toLp hg]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  rfl

/-- The integral of the indicator of one channel and one time interval is a path increment. -/
theorem wint_indicator (a : Score) (j : Channel lam) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) :
    wint S lam (Set.indicator {z | z.1 = a ∧ z.2.1 = j ∧ z.2.2 ∈ Set.Ioc s t} fun _ => 1)
      =ᵐ[S.P] fun ω => S.path lam a j t ω - S.path lam a j s ω := by
  have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  have hg := Wiener.memLp_box a j (measurableSet_Ioc (a := s) (b := t))
  have e : hg.toLp _ = Wiener.boxVec lam (a, j, ⟨t, ht1⟩) - Wiener.boxVec lam (a, j, ⟨s, hs1⟩) := by
    rw [Wiener.boxVec, Wiener.boxVec, ← MemLp.toLp_sub]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    simp only [Wiener.box, Pi.sub_apply, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioc]
    by_cases h1 : z.1 = a <;> by_cases h2 : z.2.1 = j <;> simp only [h1, h2, true_and, false_and,
      ite_false, sub_zero]
    rcases le_or_gt z.2.2 0 with h0 | h0
    · simp [not_lt.2 h0, not_lt.2 (h0.trans hs)]
    · rcases le_or_gt z.2.2 s with h3 | h3
      · simp [h0, h3, h3.trans hst, not_lt.2 h3]
      · simp [h0, h3, not_le.2 h3]
  have hw : wint S lam (Set.indicator {z | z.1 = a ∧ z.2.1 = j ∧ z.2.2 ∈ Set.Ioc s t} fun _ => 1) =
      Wiener.pathVec S lam (a, j, ⟨t, ht1⟩) - Wiener.pathVec S lam (a, j, ⟨s, hs1⟩) := by
    rw [← Wiener.iso_boxVec, ← Wiener.iso_boxVec, ← map_sub, ← e]
    exact wint_of_memLp hg
  rw [hw]
  filter_upwards [Lp.coeFn_sub (Wiener.pathVec S lam (a, j, ⟨t, ht1⟩))
    (Wiener.pathVec S lam (a, j, ⟨s, hs1⟩)), (Wiener.memLp_path S lam a j t).coeFn_toLp,
    (Wiener.memLp_path S lam a j s).coeFn_toLp] with ω h1 h2 h3
  rw [h1, Pi.sub_apply, ← h2, ← h3]
  rfl

theorem aestronglyMeasurable_wint (g : Score × Channel lam × ℝ → ℝ) :
    AEStronglyMeasurable[S.pathSigma lam] (wint S lam g) S.P := by
  by_cases hg : MemLp g 2 (chanMeasure lam)
  · rw [wint_of_memLp hg]
    exact Wiener.iso_measurable S lam _
  · rw [wint, dite_eq_right hg]
    exact (@stronglyMeasurable_const _ _ (S.pathSigma lam) _ 0).aestronglyMeasurable.congr
      (Lp.coeFn_zero ℝ 2 S.P).symm

/-- The mean-square sums over all channels converge. -/
theorem summable_endSum (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (a : Score) :
    Summable fun j : Channel lam =>
      (S.memLp_two (a, j.1) (clock lam j.1 1)).toLp (S.W (a, j.1) (clock lam j.1 1)) :=
  (Wiener.hasSum_pathVec S lam a).summable

theorem wint_const (b c : ℝ) :
    wint S lam (pairField (fun _ => b) fun _ => c) = b • S.endSum lam .price + c • S.endSum lam .orth := by
  have h1 := Wiener.memLp_kindField lam .price
  have h2 := Wiener.memLp_kindField lam .orth
  have e : (pairField (fun _ => b) fun _ => c : Score × Channel lam × ℝ → ℝ) =
      fun z => b * Wiener.kindField lam .price z + c * Wiener.kindField lam .orth z := by
    ext ⟨a, z⟩
    cases a <;> simp [pairField, Wiener.kindField]
  rw [e, wint_add (h1.const_mul b) (h2.const_mul c), wint_smul h1, wint_smul h2, wint_of_memLp h1,
    wint_of_memLp h2, Wiener.iso_kindField, Wiener.iso_kindField]

theorem integrable_exp_wint {h : Score × Channel lam × ℝ → ℝ} (hh : MemLp h 2 (chanMeasure lam)) :
    Integrable (fun ω => Real.exp (wint S lam h ω)) S.P := by
  rw [wint_of_memLp hh]
  exact Wiener.integrable_exp_isometry (Wiener.iso_law S lam) _

theorem integral_exp_wint {h : Score × Channel lam × ℝ → ℝ} (hh : MemLp h 2 (chanMeasure lam)) :
    ∫ ω, Real.exp (wint S lam h ω) ∂S.P = Real.exp ((∫ z, h z ^ 2 ∂chanMeasure lam) / 2) := by
  rw [wint_of_memLp hh, Wiener.integral_exp_isometry (Wiener.iso_law S lam), norm_sq_toLp hh]

/-- An exponential tilt shifts every integral of a deterministic field by the inner product. -/
theorem integral_wint_tilt {k : ℕ} {g : Fin k → Score × Channel lam × ℝ → ℝ}
    {h : Score × Channel lam × ℝ → ℝ} (hg : ∀ i, MemLp (g i) 2 (chanMeasure lam))
    (hh : MemLp h 2 (chanMeasure lam)) {G : (Fin k → ℝ) → ℝ} (hG : Measurable G)
    (hb : ∃ C : ℝ, ∀ x, |G x| ≤ C) :
    ∫ ω, G (fun i => wint S lam (g i) ω) *
        Real.exp (wint S lam h ω - (∫ z, h z ^ 2 ∂chanMeasure lam) / 2) ∂S.P =
      ∫ ω, G (fun i => wint S lam (g i) ω + ∫ z, g i z * h z ∂chanMeasure lam) ∂S.P := by
  obtain ⟨_, _⟩ := hb
  have h1 := Wiener.integral_isometry_tilt (Wiener.iso_law S lam) (fun i => (hg i).toLp (g i))
    (hh.toLp h) hG
  simp only [norm_sq_toLp hh, inner_toLp_toLp, ← wint_of_memLp] at h1
  exact h1

theorem rho_sq_add_sigma_sq (hρ : 0 ≤ ρ ∧ ρ ≤ 1) : ρ ^ 2 + √(1 - ρ ^ 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])]
  ring

theorem memLp_altField (ρ : ℝ) (τ : ℝ≥0) :
    MemLp (altField lam ρ τ) 2 (chanMeasure lam) := memLp_pairField (memLp_const _) (memLp_const _)

theorem integral_altField_sq (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (τ : ℝ≥0) :
    ∫ z, altField lam ρ τ z ^ 2 ∂chanMeasure lam = (τ : ℝ) ^ 2 := by
  have h := integral_chanMeasure (memLp_altField (lam := lam) ρ τ).integrable_sq
  simp only [altField, pairField, integral_const, probReal_univ, one_smul] at h ⊢
  rw [h]
  linear_combination (τ : ℝ) ^ 2 * rho_sq_add_sigma_sq hρ

theorem altDensity_ae (ρ : ℝ) (τ : ℝ≥0) :
    S.altDensity lam ρ τ =ᵐ[S.P]
      fun ω => Real.exp (wint S lam (altField lam ρ τ) ω - (τ : ℝ) ^ 2 / 2) := by
  rw [altField, wint_const]
  filter_upwards [Lp.coeFn_add ((τ * ρ) • S.endSum lam .price) ((τ * √(1 - ρ ^ 2)) • S.endSum lam .orth),
    Lp.coeFn_smul (τ * ρ) (S.endSum lam .price),
    Lp.coeFn_smul (τ * √(1 - ρ ^ 2)) (S.endSum lam .orth)] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, GaussianPaths.altDensity]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring_nf

theorem altField_add (ρ : ℝ) (s t : ℝ≥0) :
    altField lam ρ (s + t) = fun z => altField lam ρ s z + altField lam ρ t z := by
  ext ⟨a, z⟩
  cases a <;> simp [altField, pairField] <;> ring

/-- Almost surely the product of the alternative densities at `s` and `t` is the exponential of the
integral of the summed field times the constant `exp (-(s² / 2 + t² / 2))`. -/
theorem altDensity_mul_ae (ρ : ℝ) (s t : ℝ≥0) :
    (fun ω => S.altDensity lam ρ s ω * S.altDensity lam ρ t ω) =ᵐ[S.P] fun ω =>
      Real.exp (wint S lam (altField lam ρ (s + t)) ω) *
        Real.exp (-((s : ℝ) ^ 2 / 2 + (t : ℝ) ^ 2 / 2)) := by
  rw [altField_add, wint_add (memLp_altField ρ s) (memLp_altField ρ t)]
  filter_upwards [altDensity_ae (S := S) (lam := lam) ρ s, altDensity_ae (S := S) (lam := lam) ρ t,
    Lp.coeFn_add (wint S lam (altField lam ρ s)) (wint S lam (altField lam ρ t))] with ω h1 h2 h3
  rw [h1, h2, h3, Pi.add_apply, ← Real.exp_add, ← Real.exp_add]
  ring_nf

theorem memLp_altDensity (ρ : ℝ) (τ : ℝ≥0) : MemLp (S.altDensity lam ρ τ) 2 S.P := by
  have hm : AEStronglyMeasurable (S.altDensity lam ρ τ) S.P :=
    (Real.continuous_exp.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (wint S lam (altField lam ρ τ))).sub
        aestronglyMeasurable_const)).congr (altDensity_ae ρ τ).symm
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  refine ((integrable_exp_wint (memLp_altField (lam := lam) ρ (τ + τ))).mul_const _).congr
    ((altDensity_mul_ae ρ τ τ).symm.trans (ae_of_all _ fun ω => ?_))
  exact (sq _).symm

theorem integral_altDensity (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (τ : ℝ≥0) :
    ∫ ω, S.altDensity lam ρ τ ω ∂S.P = 1 := by
  rw [integral_congr_ae (altDensity_ae ρ τ)]
  simp only [sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, integral_exp_wint (memLp_altField ρ τ), integral_altField_sq hρ,
    ← Real.exp_add]
  simp

theorem integral_altDensity_mul (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (s t : ℝ≥0) :
    ∫ ω, S.altDensity lam ρ s ω * S.altDensity lam ρ t ω ∂S.P = Real.exp (s * t) := by
  rw [integral_congr_ae (altDensity_mul_ae ρ s t), integral_mul_const,
    integral_exp_wint (memLp_altField ρ (s + t)), integral_altField_sq hρ, ← Real.exp_add]
  congr 1
  push_cast
  ring

end ConditionalDriftTestPower
