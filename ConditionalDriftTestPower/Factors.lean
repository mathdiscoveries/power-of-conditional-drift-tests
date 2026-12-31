/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Recipes
public import ConditionalDriftTestPower.Designs

/-!
# The two factors of the magnitudes

For a cutoff `c`, the price factor `p` is the standardized magnitude `x = r / √v` when `x ≤ c`, and
zero otherwise. Let `s` be the mean of `p²` and `σ` a constant. The orthogonal factor is zero if
`s = 0` or `σ = 0`, and `(1 - (ρ_N / s) p) / σ` otherwise. Its mean product with the magnitude is
zero. Under the conditions of the sharp limit theorem, take the cutoff `c_N = h_N^{1/8}` and
`σ = √(1 - ρ²)`, where `ρ` is the limit of `ρ_N`. With these choices the two factors form a regime
in which one can trade.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section Factors

variable {R : Set ℝ} (ν : Measure R)

/-- The standardized magnitude `r / √v`. -/
noncomputable def unit (r : R) : ℝ := (r : ℝ) / √(secondMoment ν)

/-- The standardized magnitude below the cutoff `c`, and zero above it. -/
noncomputable def cutPrice (c : ℝ) (r : R) : ℝ := if unit ν r ≤ c then unit ν r else 0

/-- The mean square of the price factor. -/
noncomputable def cutMass (c : ℝ) : ℝ := avg ν fun r => cutPrice ν c r ^ 2

/-- The orthogonal factor. -/
noncomputable def cutOrth (c σ : ℝ) (r : R) : ℝ :=
  if cutMass ν c = 0 then 0 else (1 - rho ν / cutMass ν c * cutPrice ν c r) / σ

/-- The two factors. -/
noncomputable def cutScore (c σ : ℝ) : Score → R → ℝ
  | .price => cutPrice ν c
  | .orth => cutOrth ν c σ

variable {ν} {c σ : ℝ}

theorem measurable_unit : Measurable (unit ν) := measurable_subtype_coe.div_const _

theorem unit_nonneg (hR : ∀ r ∈ R, 0 < r) (r : R) : 0 ≤ unit ν r :=
  div_nonneg (hR r r.2).le (Real.sqrt_nonneg _)

theorem cutPrice_mem (hR : ∀ r ∈ R, 0 < r) (hc : 0 ≤ c) (r : R) :
    0 ≤ cutPrice ν c r ∧ cutPrice ν c r ≤ c := by
  unfold cutPrice
  split_ifs with h
  · exact ⟨unit_nonneg hR r, h⟩
  · exact ⟨le_rfl, hc⟩

theorem fine_cutPrice (hR : ∀ r ∈ R, 0 < r) (hc : 0 ≤ c) : Fine (cutPrice ν c) :=
  ⟨Measurable.ite (measurableSet_le measurable_unit measurable_const) measurable_unit
    measurable_const, c, fun r => by
      rw [abs_of_nonneg (cutPrice_mem hR hc r).1]; exact (cutPrice_mem hR hc r).2⟩

theorem fine_cutOrth (hR : ∀ r ∈ R, 0 < r) (hc : 0 ≤ c) : Fine (cutOrth ν c σ) :=
  Fine.ite_const (fun _ => Fine.const 0) fun _ =>
    ((Fine.const 1).sub ((Fine.const _).mul (fine_cutPrice hR hc))).div_const σ

theorem fine_cutScore (hR : ∀ r ∈ R, 0 < r) (hc : 0 ≤ c) (a : Score) : Fine (cutScore ν c σ a) := by
  cases a
  · exact fine_cutPrice hR hc
  · exact fine_cutOrth hR hc

/-- The price factor times the standardized magnitude is the square of the price factor. -/
theorem cutPrice_mul_unit (r : R) : cutPrice ν c r * unit ν r = cutPrice ν c r ^ 2 := by
  unfold cutPrice
  split_ifs <;> ring

theorem unit_sq (hv : 0 < secondMoment ν) (r : R) :
    unit ν r ^ 2 = (r : ℝ) ^ 2 / secondMoment ν := by
  rw [unit, div_pow, Real.sq_sqrt hv.le]

theorem coe_eq_unit (hv : 0 < secondMoment ν) (r : R) : (r : ℝ) = √(secondMoment ν) * unit ν r := by
  rw [unit, mul_div_cancel₀ _ (Real.sqrt_pos.2 hv).ne']

theorem memLp_unit (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν) (hv : 0 < secondMoment ν) :
    MemLp (unit ν) 2 ν := by
  refine (memLp_two_iff_integrable_sq measurable_unit.aestronglyMeasurable).2 ?_
  simp only [unit_sq hv]
  exact h2.div_const _

theorem integral_unit : ∫ r, unit ν r ∂ν = rho ν := by
  simp only [unit]; rw [integral_div, rho]

theorem integral_unit_sq (hv : 0 < secondMoment ν) : ∫ r, unit ν r ^ 2 ∂ν = 1 := by
  simp only [unit_sq hv]; rw [integral_div]; exact div_self hv.ne'

variable [IsProbabilityMeasure ν]

/-- The mean square of the part above the cutoff. -/
theorem integral_sub_sq (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν) (hv : 0 < secondMoment ν)
    (hR : ∀ r ∈ R, 0 < r) (hc : 0 ≤ c) :
    ∫ r, (unit ν r - cutPrice ν c r) ^ 2 ∂ν = 1 - cutMass ν c := by
  have e : ∀ r, (unit ν r - cutPrice ν c r) ^ 2 = unit ν r ^ 2 - cutPrice ν c r ^ 2 := fun r => by
    linear_combination (-2 : ℝ) * cutPrice_mul_unit (ν := ν) (c := c) r
  simp only [e]
  rw [integral_sub (memLp_unit h2 hv).integrable_sq (((fine_cutPrice hR hc).pow 2).integrable _),
    integral_unit_sq hv]
  rfl

omit [IsProbabilityMeasure ν] in
theorem cutMass_nonneg : 0 ≤ cutMass ν c := avg_nonneg ν fun _ => sq_nonneg _

theorem cutMass_le_one (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν) (hv : 0 < secondMoment ν)
    (hR : ∀ r ∈ R, 0 < r) (hc : 0 ≤ c) : cutMass ν c ≤ 1 := by
  have h := integral_sub_sq h2 hv hR hc
  have h0 : 0 ≤ ∫ r, (unit ν r - cutPrice ν c r) ^ 2 ∂ν := integral_nonneg fun r => sq_nonneg _
  linarith

/-- The mean square of the part above the cutoff `c` is at most the tail moment at each level
`K ≤ c²`. -/
theorem ofReal_one_sub_cutMass_le (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν)
    (hv : 0 < secondMoment ν) (hR : ∀ r ∈ R, 0 < r) (hc : 0 ≤ c) {K : ℝ} (hK : K ≤ c ^ 2) :
    ENNReal.ofReal (1 - cutMass ν c) ≤ tailMoment ν K := by
  have hm : MemLp (fun r => unit ν r - cutPrice ν c r) 2 ν :=
    (memLp_unit h2 hv).sub ((fine_cutPrice hR hc).memLp _ _)
  have hs : MeasurableSet {r : R | K * secondMoment ν < (r : ℝ) ^ 2} :=
    measurableSet_lt measurable_const (measurable_subtype_coe.pow_const 2)
  rw [← integral_sub_sq h2 hv hR hc, ofReal_integral_eq_lintegral_ofReal hm.integrable_sq
    (ae_of_all _ fun r => sq_nonneg _), tailMoment, ← lintegral_indicator hs]
  refine lintegral_mono fun r => ?_
  by_cases hr : unit ν r ≤ c
  · simp [cutPrice, hr]
  · have h1 : K * secondMoment ν < (r : ℝ) ^ 2 := by
      have h3 : c ^ 2 < unit ν r ^ 2 := pow_lt_pow_left₀ (not_le.1 hr) hc two_ne_zero
      rw [unit_sq hv, lt_div_iff₀ hv] at h3
      exact (mul_le_mul_of_nonneg_right hK hv.le).trans_lt h3
    rw [Set.indicator_of_mem (show r ∈ {r : R | K * secondMoment ν < (r : ℝ) ^ 2} from h1),
      cutPrice, ite_eq_right hr, sub_zero, unit_sq hv]

theorem abs_rho_sub_le (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν) (hv : 0 < secondMoment ν)
    (hR : ∀ r ∈ R, 0 < r) (hc : 0 ≤ c) :
    |avg ν (cutPrice ν c) - rho ν| ≤ √(1 - cutMass ν c) := by
  have hm : MemLp (fun r => unit ν r - cutPrice ν c r) 2 ν :=
    (memLp_unit h2 hv).sub ((fine_cutPrice hR hc).memLp _ _)
  rw [← integral_sub_sq h2 hv hR hc, abs_sub_comm, ← integral_unit (ν := ν)]
  refine le_trans ?_ (integral_abs_le_sqrt hm)
  rw [avg, ← integral_sub ((memLp_unit h2 hv).integrable one_le_two)
    ((fine_cutPrice hR hc).integrable _)]
  exact abs_integral_le_integral_abs

/-- The two factors are calibrated to the magnitude law. -/
theorem calibrated_cutScore (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν)
    (hv : 0 < secondMoment ν) (hR : ∀ r ∈ R, 0 < r) (hc : 0 ≤ c) :
    Calibrated ν (cutScore ν c σ) := by
  have fp := fine_cutPrice (ν := ν) hR hc
  have e1 : ∫ r, cutPrice ν c r * (r : ℝ) ∂ν = cutMass ν c * √(secondMoment ν) := by
    have e : ∀ r : R, cutPrice ν c r * (r : ℝ) = √(secondMoment ν) * cutPrice ν c r ^ 2 := fun r => by
      rw [← cutPrice_mul_unit]
      conv_lhs => rw [coe_eq_unit hv r]
      ring
    simp only [e]
    rw [integral_const_mul, mul_comm]; rfl
  refine ⟨h2, ⟨cutMass ν c, cutMass_nonneg, cutMass_le_one h2 hv hR hc, e1⟩, ?_⟩
  show ∫ r, cutOrth ν c σ r * (r : ℝ) ∂ν = 0
  by_cases h0 : cutMass ν c = 0
  · simp [cutOrth, h0]
  · have hi : Integrable (fun r : R => (r : ℝ)) ν := integrable_magnitude h2
    have e : ∀ r : R, cutOrth ν c σ r * (r : ℝ) =
        σ⁻¹ * (r : ℝ) - σ⁻¹ * (rho ν / cutMass ν c) * (cutPrice ν c r * (r : ℝ)) := fun r => by
      rw [cutOrth, ite_eq_right h0]; ring
    simp only [e]
    rw [integral_sub (hi.const_mul _) ((fp.mul_integrable hi).const_mul _), integral_const_mul,
      integral_const_mul, e1]
    have e2 : ∫ r : R, (r : ℝ) ∂ν = rho ν * √(secondMoment ν) := by
      rw [rho, div_mul_cancel₀ _ (Real.sqrt_pos.2 hv).ne']
    rw [e2]
    field_simp
    ring

end Factors

section Sequence

variable {d : ℕ → WordDesign} {lam : ℝ≥0∞} {ρ : ℝ}

theorem IsRegime.clockRegime (h : IsRegime d lam) :
    ClockRegime atTop (fun N => (d N).m) (fun N => (d N).n) lam :=
  ⟨h.words, h.length, h.clock, h.density⟩

/-- The cutoff `h^{1/8}`. -/
noncomputable def cutoff (d : ℕ → WordDesign) (N : ℕ) : ℝ := √√√(d N).h

theorem cutoff_nonneg (N : ℕ) : 0 ≤ cutoff d N := Real.sqrt_nonneg _

theorem cutoff_pow_four (N : ℕ) : cutoff d N ^ 4 = √(d N).h := by
  rw [show cutoff d N ^ 4 = (cutoff d N ^ 2) ^ 2 by ring, cutoff, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem tendsto_cutoff (h : IsRegime d lam) : Tendsto (cutoff d) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp h.clock))

/-- In a regime with negligible tails the mean square of the price factor tends to one. -/
theorem tendsto_cutMass (h : IsRegime d lam) (ht : HasNegligibleTails d) :
    Tendsto (fun N => cutMass (d N).law (cutoff d N)) atTop (𝓝 1) := by
  have := fun N => (d N).prob
  have h1 : Tendsto (fun N => ENNReal.ofReal (1 - cutMass (d N).law (cutoff d N))) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨K, hK⟩ := (ht.eventually_lt_const hε).exists
    have h3 := eventually_lt_of_limsup_lt hK
    have h4 := ((tendsto_pow_atTop two_ne_zero).comp (tendsto_cutoff h)).eventually_ge_atTop K
    filter_upwards [h3, h4] with N h5 h6
    exact (ofReal_one_sub_cutMass_le (d N).finite_moment (secondMoment_pos (d N)) (d N).radii_pos
      (cutoff_nonneg N) h6).trans h5.le
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have h3 : Tendsto (fun N => 1 - cutMass (d N).law (cutoff d N)) atTop (𝓝 0) := by
    refine h2.congr fun N => ?_
    exact ENNReal.toReal_ofReal (sub_nonneg.2 (cutMass_le_one (d N).finite_moment
      (secondMoment_pos (d N)) (d N).radii_pos (cutoff_nonneg N)))
  simpa using h3.const_sub 1

/-- The two factors along a sequence of designs. -/
noncomputable def factors (d : ℕ → WordDesign) (ρ : ℝ) (N : ℕ) : Score → (d N).radii → ℝ :=
  cutScore (d N).law (cutoff d N) √(1 - ρ ^ 2)

theorem calibrated_factors (N : ℕ) : Calibrated (d N).law (factors d ρ N) := by
  have := (d N).prob
  exact calibrated_cutScore (d N).finite_moment (secondMoment_pos (d N)) (d N).radii_pos
    (cutoff_nonneg N)

/-- **The factors form a regime** along designs with `IsRegime d lam`, when `ρ_N → ρ ∈ (0, 1)` and
the normalized squared magnitudes have negligible tails. -/
theorem magRegime_factors (h : IsRegime d lam) (h0 : 0 < ρ) (h1 : ρ < 1)
    (hρ : Tendsto (fun N => rho (d N).law) atTop (𝓝 ρ)) (ht : HasNegligibleTails d) :
    MagRegime atTop (fun N => (d N).m) (fun N => (d N).n) (fun N => (d N).law) lam ρ (factors d ρ)
      (cutoff d) := by
  have := fun N => (d N).prob
  have hσ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  set σ : ℝ := √(1 - ρ ^ 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hσ2
  have hσs : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hσ2.le
  have fp : ∀ N, Fine (cutPrice (d N).law (cutoff d N)) := fun N =>
    fine_cutPrice (d N).radii_pos (cutoff_nonneg N)
  set sq : ℕ → ℝ := fun N => cutMass (d N).law (cutoff d N) with hsq
  have ls : Tendsto sq atTop (𝓝 1) := tendsto_cutMass h ht
  set a : ℕ → ℝ := fun N => avg (d N).law (cutPrice (d N).law (cutoff d N)) with ha
  have la : Tendsto a atTop (𝓝 ρ) := by
    have h2 : Tendsto (fun N => √(1 - sq N)) atTop (𝓝 0) := by
      have := (ls.const_sub 1).sqrt
      simpa using this
    have h3 : Tendsto (fun N => a N - rho (d N).law) atTop (𝓝 0) :=
      squeeze_zero_norm (fun N => abs_rho_sub_le (d N).finite_moment (secondMoment_pos (d N))
        (d N).radii_pos (cutoff_nonneg N)) h2
    simpa using h3.add hρ
  set q : ℕ → ℝ := fun N => rho (d N).law / sq N with hq
  have lq : Tendsto q atTop (𝓝 ρ) := by
    have := hρ.div ls one_ne_zero
    rw [div_one] at this
    exact this
  have hs0 : ∀ᶠ N in atTop, 0 < sq N := ls.eventually_const_lt one_pos
  have eo : ∀ᶠ N in atTop, ∀ r, factors d ρ N .orth r =
      (1 - q N * cutPrice (d N).law (cutoff d N) r) / σ := hs0.mono fun N hN r =>
    ite_eq_right hN.ne'
  have ep : ∀ N r, factors d ρ N .price r = cutPrice (d N).law (cutoff d N) r := fun N r => rfl
  refine ⟨h.clockRegime, ⟨h0, h1⟩, fun N a => fine_cutScore (d N).radii_pos (cutoff_nonneg N) a,
    fun b => ?_, fun b b' => ?_, 3 / σ + 1, by linarith [div_pos three_pos hσ0], ?_⟩
  · cases b
    · exact la
    · have l : Tendsto (fun N => (1 - q N * a N) / σ) atTop (𝓝 ((1 - ρ * ρ) / σ)) :=
        ((lq.mul la).const_sub 1).div_const σ
      have e : (1 - ρ * ρ) / σ = load (lam := lam) ρ none .orth := by
        show _ = σ
        rw [div_eq_iff hσ0.ne', ← pow_two σ, hσs]; ring
      rw [e] at l
      refine l.congr' (eo.mono fun N hN => ?_)
      have : factors d ρ N .orth = fun r =>
          σ⁻¹ * 1 - σ⁻¹ * q N * cutPrice (d N).law (cutoff d N) r := by
        ext r; rw [hN]; ring
      show _ = avg _ (factors d ρ N .orth)
      rw [this, avg_sub _ (Fine.const _) ((Fine.const _).mul (fp N)), avg_const, avg_const_mul]
      ring
  · have lpo : Tendsto (fun N => (a N - q N * sq N) / σ) atTop (𝓝 0) := by
      have := (la.sub (lq.mul ls)).div_const σ
      simpa using this
    have epo : ∀ᶠ N in atTop, (a N - q N * sq N) / σ = avg (d N).law fun r =>
        factors d ρ N .price r * factors d ρ N .orth r := eo.mono fun N hN => by
      have : (fun r => factors d ρ N .price r * factors d ρ N .orth r) = fun r =>
          σ⁻¹ * cutPrice (d N).law (cutoff d N) r -
            σ⁻¹ * q N * cutPrice (d N).law (cutoff d N) r ^ 2 := by
        ext r; rw [hN, ep]; ring
      rw [this, avg_sub _ ((Fine.const _).mul (fp N)) ((Fine.const _).mul ((fp N).pow 2)),
        avg_const_mul, avg_const_mul]
      show _ = σ⁻¹ * a N - σ⁻¹ * q N * sq N
      ring
    cases b <;> cases b'
    · simp only [ite_true]
      refine ls.congr fun N => ?_
      show avg _ _ = avg _ _
      congr 1; ext r; exact pow_two _
    · simpa using lpo.congr' epo
    · have : ∀ N, (avg (d N).law fun r => factors d ρ N .orth r * factors d ρ N .price r) =
          avg (d N).law fun r => factors d ρ N .price r * factors d ρ N .orth r := fun N => by
        simp only [mul_comm]
      simp only [this]
      simpa using lpo.congr' epo
    · simp only [ite_true]
      have l : Tendsto (fun N => (1 - 2 * q N * a N + q N ^ 2 * sq N) / σ ^ 2) atTop
          (𝓝 ((1 - 2 * ρ * ρ + ρ ^ 2 * 1) / σ ^ 2)) :=
        ((((lq.const_mul 2).mul la).const_sub 1).add ((lq.pow 2).mul ls)).div_const _
      have e : (1 - 2 * ρ * ρ + ρ ^ 2 * 1) / σ ^ 2 = 1 := by
        rw [hσs]; rw [div_eq_one_iff_eq hσ2.ne']; ring
      rw [e] at l
      refine l.congr' (eo.mono fun N hN => ?_)
      have : (fun r => factors d ρ N .orth r * factors d ρ N .orth r) = fun r =>
          ((σ ^ 2)⁻¹ - (σ ^ 2)⁻¹ * (2 * q N) * cutPrice (d N).law (cutoff d N) r) +
            (σ ^ 2)⁻¹ * q N ^ 2 * cutPrice (d N).law (cutoff d N) r ^ 2 := by
        ext r; rw [hN]; field_simp; ring
      show _ = avg _ fun r => factors d ρ N .orth r * factors d ρ N .orth r
      rw [this, avg_add _ ((Fine.const _).sub ((Fine.const _).mul (fp N)))
        ((Fine.const _).mul ((fp N).pow 2)), avg_sub _ (Fine.const _) ((Fine.const _).mul (fp N)),
        avg_const, avg_const_mul, avg_const_mul]
      show _ = (σ ^ 2)⁻¹ - (σ ^ 2)⁻¹ * (2 * q N) * a N + (σ ^ 2)⁻¹ * q N ^ 2 * sq N
      ring
  · filter_upwards [eo, (tendsto_cutoff h).eventually_ge_atTop 1,
      lq.abs.eventually_lt_const (show |ρ| < 2 by rw [abs_of_pos h0]; linarith)] with N hN hc hqN
    refine ⟨hc, (cutoff_pow_four N).le, fun b r => ?_⟩
    have hp := cutPrice_mem (ν := (d N).law) (d N).radii_pos (cutoff_nonneg (d := d) N) r
    have h3 : 0 < 3 / σ := div_pos three_pos hσ0
    cases b
    · rw [ep, abs_of_nonneg hp.1]
      nlinarith [mul_nonneg h3.le (cutoff_nonneg (d := d) N)]
    · rw [hN, abs_div, abs_of_pos hσ0]
      have h4 : |1 - q N * cutPrice (d N).law (cutoff d N) r| ≤ 3 * cutoff d N := by
        refine (abs_sub _ _).trans ?_
        rw [abs_one, abs_mul, abs_of_nonneg hp.1]
        nlinarith [mul_le_mul hqN.le hp.2 hp.1 zero_le_two]
      calc _ ≤ 3 * cutoff d N / σ := div_le_div_of_nonneg_right h4 hσ0.le
        _ = 3 / σ * cutoff d N := by ring
        _ ≤ _ := by nlinarith [cutoff_nonneg (d := d) N]

/-- The smaller of the record length and the clock. -/
noncomputable def shortClock (d : ℕ → WordDesign) (N : ℕ) : ℝ := min ((d N).n : ℝ) (d N).h

/-- The ratio `M_N / √(v_N min(n, h))` as a real number when `M_N` is finite, and zero when `M_N` is
infinite. -/
noncomputable def realRatio (d : ℕ → WordDesign) (N : ℕ) : ℝ := (d N).radiusRatio.toReal

/-- The gate height `1 / √(w min(n, h))`, where `w` is the ratio `M_N / √(v_N min(n, h))`, when
`M_N` is finite. It is zero when `M_N` is infinite. -/
noncomputable def gateHeight (d : ℕ → WordDesign) (N : ℕ) : ℝ :=
  (√(realRatio d N) * √(shortClock d N))⁻¹

/-- The supremum `M_N / √v_N` of the standardized magnitudes when `M_N` is finite, and zero when
`M_N` is infinite. -/
noncomputable def largest (d : ℕ → WordDesign) (N : ℕ) : ℝ := realRatio d N * √(shortClock d N)

theorem shortClock_pos (N : ℕ) : 0 < shortClock d N := by
  have : 2 ≤ (d N).n := (d N).two_le_n
  exact lt_min (by exact_mod_cast (by omega : 0 < (d N).n)) (d N).h_pos

/-- When the ratio is finite, the magnitudes are at most `largest * √v`. -/
theorem unit_le_largest {N : ℕ} (hf : (d N).radiusRatio ≠ ⊤) (r : (d N).radii) :
    unit (d N).law r ≤ largest d N := by
  have hv := secondMoment_pos (d N)
  have hμ := shortClock_pos (d := d) N
  have hs : 0 < √(secondMoment (d N).law * shortClock d N) := Real.sqrt_pos.2 (mul_pos hv hμ)
  have h1 : ENNReal.ofReal r / ENNReal.ofReal √(secondMoment (d N).law * shortClock d N) ≤
      (d N).radiusRatio := ENNReal.div_le_div_right (le_supRadius r.2) _
  rw [← ENNReal.ofReal_div_of_pos hs] at h1
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hf).1 h1
  rw [Real.sqrt_mul hv.le, ← div_div, div_le_iff₀ (Real.sqrt_pos.2 hμ)] at h2
  exact h2

theorem one_le_largest {N : ℕ} (hf : (d N).radiusRatio ≠ ⊤) : 1 ≤ largest d N := by
  have := (d N).prob
  have hv := secondMoment_pos (d N)
  have h0 : 0 ≤ largest d N := mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  have h1 : (1 : ℝ) ≤ largest d N ^ 2 := by
    rw [← integral_unit_sq hv]
    calc _ ≤ ∫ _r, largest d N ^ 2 ∂(d N).law :=
          integral_mono (memLp_unit (d N).finite_moment hv).integrable_sq (integrable_const _)
            fun r => pow_le_pow_left₀ (unit_nonneg (d N).radii_pos r) (unit_le_largest hf r) 2
      _ = _ := by simp
  exact (one_le_sq_iff₀ h0).1 h1

/-- **The magnitudes allow trading** along designs with `IsRegime d lam` and for `ζ ≥ 0`, when
`M_N / √(v_N min(n, h)) → 0`. -/
theorem tradable_factors (h : IsRegime d lam) (hM : Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 0))
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    Tradable atTop (fun N => (d N).m) (fun N => (d N).n) (fun N => (d N).law) (factors d ρ) ζ
      (gateHeight d) (largest d) := by
  have := fun N => (d N).prob
  have hf : ∀ᶠ N in atTop, (d N).radiusRatio ≠ ⊤ :=
    (hM.eventually_lt_const ENNReal.zero_lt_top).mono fun N hN => hN.ne
  have hw : Tendsto (realRatio d) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hM
  have hsw : Tendsto (fun N => √(realRatio d N)) atTop (𝓝 0) := by simpa using hw.sqrt
  have hw0 : ∀ᶠ N in atTop, 0 < realRatio d N := hf.mono fun N hN => by
    have h1 := one_le_largest hN
    by_contra h2
    have h3 : realRatio d N = 0 := le_antisymm (not_lt.1 h2) ENNReal.toReal_nonneg
    rw [largest, h3, zero_mul] at h1
    exact absurd h1 (by norm_num)
  refine ⟨Eventually.of_forall fun N => secondMoment_pos (d N), ?_, Eventually.of_forall fun N r => ?_,
    ?_, Eventually.of_forall fun N => inv_nonneg.2 (by positivity), ?_, ?_⟩
  · filter_upwards [hf] with N hN
    refine ⟨measurable_subtype_coe, √(secondMoment (d N).law) * largest d N, fun r => ?_⟩
    rw [abs_of_pos ((d N).radii_pos r r.2), coe_eq_unit (secondMoment_pos (d N)) r]
    exact mul_le_mul_of_nonneg_left (unit_le_largest hN r) (Real.sqrt_nonneg _)
  · show cutPrice _ _ r = _ ∨ cutPrice _ _ r = 0
    unfold cutPrice
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · refine GateSmall.of_fourth (hw0.mono fun N hN => inv_pos.2 (mul_pos (Real.sqrt_pos.2 hN)
      (Real.sqrt_pos.2 (shortClock_pos N)))) ?_
    refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ => integral_nonneg fun ω => by positivity)) ?_
      (by simpa using hw.mul_const 4000)
    filter_upwards [eventually_min_mul_fourth_le h.clockRegime (fun N => (d N).law), hw0] with N h1 h2
    have e : (gateHeight d N ^ 2)⁻¹ = realRatio d N * shortClock d N := by
      rw [gateHeight, inv_pow, inv_inv, mul_pow, Real.sq_sqrt h2.le,
        Real.sq_sqrt (shortClock_pos N).le]
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 h2.le
  · filter_upwards [hf] with N hN
    refine ⟨zero_le_one.trans (one_le_largest hN), fun r => ?_⟩
    rw [abs_of_pos ((d N).radii_pos r r.2)]
    exact unit_le_largest hN r
  · have lim : Tendsto (fun N => √(realRatio d N) + 2 * ζ * (realRatio d N * √(realRatio d N))) atTop
        (𝓝 0) := by simpa using hsw.add ((hw.mul hsw).const_mul (2 * ζ))
    refine squeeze_zero' ?_ ?_ lim
    · filter_upwards [hf] with N hN
      have := one_le_largest hN
      have h2 : 0 ≤ driftCap ζ (d N).m (d N).n := div_nonneg hζ (Real.sqrt_nonneg _)
      have h3 : 0 ≤ gateHeight d N := inv_nonneg.2 (by positivity)
      positivity
    · filter_upwards [hf, hw0] with N hN hw
      have h1 := one_le_largest hN
      set w := realRatio d N
      set μ := shortClock d N with hμ'
      have hμ : 0 < μ := shortClock_pos N
      have hsμ : 0 < √μ := Real.sqrt_pos.2 hμ
      have hsw : 0 < √w := Real.sqrt_pos.2 hw
      have hww : √w * √w = w := Real.mul_self_sqrt hw.le
      have hmm : √μ * √μ = μ := Real.mul_self_sqrt hμ.le
      have hκ : driftCap ζ (d N).m (d N).n ≤ ζ / √μ :=
        div_le_div_of_nonneg_left hζ hsμ (Real.sqrt_le_sqrt (min_le_right _ _))
      have hκ0 : 0 ≤ driftCap ζ (d N).m (d N).n := div_nonneg hζ (Real.sqrt_nonneg _)
      have hX : largest d N = w * √μ := rfl
      have hδ : gateHeight d N = (√w * √μ)⁻¹ := rfl
      have hδ0 : 0 < gateHeight d N := by rw [hδ]; positivity
      have h2 : 1 + largest d N ^ 2 ≤ 2 * largest d N ^ 2 := by nlinarith
      calc _ ≤ gateHeight d N * (largest d N + ζ / √μ * (2 * largest d N ^ 2)) := by gcongr
        _ = √w + 2 * ζ * (w * √w) := by
          rw [hX, hδ]
          have : w = √w ^ 2 := by rw [pow_two, hww]
          rw [this, Real.sqrt_sq hsw.le]
          field_simp

end Sequence

end ConditionalDriftTestPower
