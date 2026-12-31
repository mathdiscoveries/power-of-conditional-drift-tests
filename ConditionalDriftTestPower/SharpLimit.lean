/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Factors
public import ConditionalDriftTestPower.RecordCurves
public import ConditionalDriftTestPower.SetLimit
public import ConditionalDriftTestPower.Filters

/-!
# The limit of the record power curves

Let `0 < α < 1` and `ζ > 0`. Along designs with `m, n, h → ∞` and `n / 2^m → λ ∈ [0, ∞]`, if
`M_N / √(v_N min(n, h)) → 0`, `ρ_N → ρ ∈ (0, 1)` and the normalized squared magnitudes have
negligible tails, the closed sets of record power curves converge in Hausdorff distance to the
closed set of Gaussian power curves, and the best power has a normal limit at each fixed `τ ≥ 0`.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

section

variable {lam : ℝ≥0∞} {m n : ℕ → ℕ} {R : ℕ → Set ℝ} {νs : ∀ i, Measure (R i)}
  [∀ i, IsProbabilityMeasure (νs i)] {ρ : ℝ} {g : ∀ i, Score → R i → ℝ} {c δ X : ℕ → ℝ} {α ζ : ℝ}

/-- Along an ultrafilter the power curves of level-`α` tests converge to a Gaussian power curve. -/
theorem exists_curve_limit (S : GaussianPaths.{u}) (hζ : 0 ≤ ζ)
    (h : MagRegime atTop m n νs lam ρ g c) (hcal : ∀ i, Calibrated (νs i) (g i))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {p : ℕ → C(ℝ≥0, ℝ)}
    (hp : ∀ᶠ i in (U : Filter ℕ), p i ∈ recordCurves α ζ (m i) (n i) (νs i)) :
    ∃ q ∈ S.region α ζ lam ρ, Tendsto p U (𝓝 q) := by
  have h1 : ∀ i, ∃ φ : Record (R i) (m i) (n i) → ℝ, p i ∈ recordCurves α ζ (m i) (n i) (νs i) →
      IsLevelTest α ζ φ ∧ ∀ τ, p i τ = power (νs i) φ τ := fun i => by
    by_cases hi : p i ∈ recordCurves α ζ (m i) (n i) (νs i)
    · obtain ⟨φ, hφ, e⟩ := hi
      exact ⟨φ, fun _ => ⟨hφ, e⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose φ hφ using h1
  obtain ⟨q, hq, hlim⟩ := exists_region_limit S hζ h hcal U hU (hp.mono fun i hi => (hφ i hi).1)
  exact ⟨q, hq, tendsto_curve_of_continuous U fun t τ ht =>
    (hlim t τ ht).congr' (hp.mono fun i hi => ((hφ i hi).2 _).symm)⟩

/-- **The set limit.** In a calibrated regime in which one can trade, the sets of record power curves
converge to the set of Gaussian power curves. -/
theorem setLim_record (S : GaussianPaths.{u}) (hα : 0 < α ∧ α < 1) (hζ : 0 ≤ ζ)
    (h : MagRegime atTop m n νs lam ρ g c) (hcal : ∀ i, Calibrated (νs i) (g i))
    (hT : Tradable atTop m n νs g ζ δ X) :
    SetLim atTop (fun i => recordCurves α ζ (m i) (n i) (νs i)) (S.region α ζ lam ρ) := by
  refine ⟨fun U hU p hp => exists_curve_limit S hζ h hcal hU hp, fun p hp W hW => ?_⟩
  obtain ⟨T, e, he, hTe⟩ := exists_window (region_subset h.rho_mem' α ζ hp) (interior_mem_nhds.2 hW)
  obtain ⟨Φ, hL, hΦ⟩ := exists_tests S hα hζ h hT hp T he
  have hmem : ∀ i, powerCurve (νs i) (hL i).1 ∈ recordCurves α ζ (m i) (n i) (νs i) := fun i =>
    ⟨Φ i, hL i, fun _ => rfl⟩
  suffices hW' : ∀ᶠ i in atTop, powerCurve (νs i) (hL i).1 ∈ W from
    hW'.mono fun i hi => ⟨_, hmem i, hi⟩
  by_contra hne
  obtain ⟨U, hU, h1⟩ := exists_ultrafilter_of_not hne
  obtain ⟨q, hq, hlim⟩ := exists_curve_limit S hζ h hcal hU
    (p := fun i => powerCurve (νs i) (hL i).1) (Eventually.of_forall hmem)
  have hqW : q ∈ interior W := hTe q (region_subset h.rho_mem' α ζ hq) fun τ hτ => by
    have h2 : Tendsto (fun i => powerCurve (νs i) (hL i).1 τ) U (𝓝 (q τ)) :=
      ((continuous_eval_const τ).tendsto q).comp hlim
    exact le_of_tendsto (h2.sub_const (p τ)).abs (hU (hΦ τ hτ))
  obtain ⟨i, hi, hi'⟩ := (h1.and (hlim.eventually (mem_interior_iff_mem_nhds.1 hqW))).exists
  exact hi hi'

/-- **The limit of the best power** in a calibrated regime in which one can trade. -/
theorem tendsto_bestPower (S : GaussianPaths.{u}) (hα : 0 < α ∧ α < 1) (hζ : 0 ≤ ζ)
    (h : MagRegime atTop m n νs lam ρ g c) (hcal : ∀ i, Calibrated (νs i) (g i))
    (hT : Tradable atTop m n νs g ζ δ X) (τ : ℝ≥0) :
    Tendsto (fun i => bestPower α ζ (m i) (n i) (νs i) τ) atTop (𝓝 (envelope α ζ lam ρ τ)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨p, hp, hpτ⟩ := exists_region_eq_envelope S (lam := lam) h.rho_mem' hα hζ τ
    obtain ⟨Φ, hL, hΦ⟩ := exists_tests S hα hζ h hT hp τ (half_pos (sub_pos.2 ha))
    filter_upwards [hΦ τ le_rfl] with i hi
    have h1 := (abs_le.1 hi).1
    have h2 := le_bestPower (νs i) (hL i) τ
    rw [hpτ] at h1
    linarith
  · obtain ⟨b, hb1, hb2⟩ := exists_between ha
    suffices hb : ∀ᶠ i in atTop, ∀ φ : Record (R i) (m i) (n i) → ℝ, IsLevelTest α ζ φ →
        power (νs i) φ τ ≤ b from
      hb.mono fun i hi => (bestPower_le hα.1.le hα.2.le (νs i) hi).trans_lt hb2
    by_contra hne
    obtain ⟨U, hU, h1⟩ := exists_ultrafilter_of_not hne
    have h2 : ∀ i, ∃ φ : Record (R i) (m i) (n i) → ℝ, (¬ ∀ φ : Record (R i) (m i) (n i) → ℝ,
        IsLevelTest α ζ φ → power (νs i) φ τ ≤ b) → IsLevelTest α ζ φ ∧ b < power (νs i) φ τ :=
      fun i => by
        by_cases hi : ∀ φ : Record (R i) (m i) (n i) → ℝ, IsLevelTest α ζ φ → power (νs i) φ τ ≤ b
        · exact ⟨0, fun h => absurd hi h⟩
        · push Not at hi
          obtain ⟨φ, h1, h2⟩ := hi
          exact ⟨φ, fun _ => ⟨h1, h2⟩⟩
    choose φ hφ using h2
    obtain ⟨q, hq, hlim⟩ := exists_region_limit S hζ h hcal U hU (h1.mono fun i hi => (hφ i hi).1)
    have h3 : b ≤ q τ := ge_of_tendsto (hlim (fun _ => τ) τ tendsto_const_nhds)
      (h1.mono fun i hi => (hφ i hi).2.le)
    exact absurd (h3.trans (region_le_envelope h.rho_mem' hα hζ hq τ)) (not_le.2 hb1)

end

/-- Passing to the closure of the first set costs an arbitrarily small amount in the distance of two
sets of curves. -/
theorem Within.closure_left {r ε : ℝ} {A B : Set C(ℝ≥0, ℝ)} (hA : A ⊆ curveSpace)
    (hB : B ⊆ curveSpace) (h : Within r A B) (hε : 0 < ε) : Within (r + ε) (closure A) B := by
  have hA' : closure A ⊆ curveSpace := closure_minimal hA isClosed_curveSpace
  constructor
  · intro p hp
    obtain ⟨p', hp', hpA⟩ := mem_closure_iff_nhds.1 hp _ (ball_mem_nhds (hA' hp) hε)
    obtain ⟨q, hq, h1⟩ := h.1 p' hpA
    refine ⟨q, hq, (curveDist_triangle (hA' hp) (hA hpA) (hB hq)).trans ?_⟩
    have h2 := hp' (hA hpA)
    rw [curveDist_comm p p']
    linarith
  · intro q hq
    obtain ⟨p, hp, h1⟩ := h.2 q hq
    exact ⟨p, subset_closure hp, h1.trans (by linarith)⟩

/-- For `0 ≤ ρ ≤ 1` and `ζ > 0` the norm of `(ρ τ - c)_+` over the channel clocks is the shift
`s_λ(τ)`. -/
theorem driftShift_eq_limitShift {ρ ζ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hζ : 0 < ζ) (lam : ℝ≥0∞)
    (τ : ℝ≥0) : driftShift ζ lam ρ τ = limitShift ζ lam ρ τ := by
  have h0 : 0 ≤ driftShift ζ lam ρ τ := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq h0]
  by_cases h1 : lam = 0
  · subst h1
    rw [driftShift_sq_zero, Real.sqrt_sq (le_max_right _ _), limitShift, ite_eq_left rfl]
  by_cases h2 : lam = ⊤
  · subst h2
    have h3 : 0 ≤ ρ * (τ : ℝ) := mul_nonneg hρ.1 (NNReal.coe_nonneg τ)
    rw [driftShift_sq_top hρ, Real.sqrt_sq h3, limitShift, ite_eq_right h1,
      ite_eq_left rfl]
  · rw [driftShift_sq_interior hρ hζ (pos_iff_ne_zero.2 h1) (lt_top_iff_ne_top.2 h2), limitShift,
      ite_eq_right h1, ite_eq_right h2]

/-- **Part (C) of the main theorem.** Let `0 < α < 1` and `ζ > 0`. Along every sequence of designs
with `m, n, h → ∞` and `n / 2^m → λ`, if `M_N / √(v_N min(n, h)) → 0`, `ρ_N → ρ ∈ (0, 1)` and the
normalized squared magnitudes have negligible tails, the closed sets of record power curves converge
to the closed set of Gaussian power curves, and the best powers converge. -/
theorem sharp_limit (S : GaussianPaths.{u}) {α ζ : ℝ} (hα : 0 < α ∧ α < 1) (hζ : 0 < ζ)
    {d : ℕ → WordDesign} {lam : ℝ≥0∞} {ρ : ℝ} (h : IsRegime d lam)
    (hM : Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 0)) (h0 : 0 < ρ) (h1 : ρ < 1)
    (hρ : Tendsto (fun N => rho (d N).law) atTop (𝓝 ρ)) (ht : HasNegligibleTails d) :
    Tendsto (fun N => curveHausdorff (closure ((d N).curves α ζ)) (closure (S.region α ζ lam ρ)))
        atTop (𝓝 0) ∧
      ∀ τ : ℝ≥0, Tendsto (fun N => (d N).beta α ζ τ) atTop
        (𝓝 (normalCDF (normalQuantile α + limitShift ζ lam ρ τ))) := by
  have := fun N => (d N).prob
  have hreg := magRegime_factors h h0 h1 hρ ht
  have hT := tradable_factors (ρ := ρ) h hM hζ.le
  have hρ' := hreg.rho_mem'
  have hc := isCompact_region (S := S) (lam := lam) hρ' α ζ
  have hB := region_subset (S := S) (lam := lam) hρ' α ζ
  have hA : ∀ N, (d N).curves α ζ ⊆ curveSpace := fun N => recordCurves_subset α ζ (d N).law
  constructor
  · rw [hc.isClosed.closure_eq, tendsto_curveHausdorff_iff]
    intro r hr
    have hs := setLim_record S hα hζ.le hreg (fun N => calibrated_factors N) hT
    filter_upwards [hs.within hA hB hc (half_pos hr)] with N hN
    have := Within.closure_left (hA N) hB hN (half_pos hr)
    rwa [add_halves] at this
  · intro τ
    rw [← driftShift_eq_limitShift hρ' hζ]
    exact tendsto_bestPower S hα hζ.le hreg (fun N => calibrated_factors N) hT τ

end ConditionalDriftTestPower
