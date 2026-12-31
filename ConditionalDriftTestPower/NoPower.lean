/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Factors
public import ConditionalDriftTestPower.SetLimit

/-!
# No power beyond the threshold

Let `0 < α < 1` and `ζ > 0`. Along designs with `m, n, h → ∞` and `n / 2^m → λ ∈ [0, ∞]`, if
`M_N / √(v_N min(n, h)) → ∞`, the best power tends to `α`, uniformly over bounded strengths. The
likelihood of the alternatives depends only on the signs, so its uniform integrability may be
checked for one fixed magnitude law on two points.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

/-! ### The likelihood depends on the signs only -/

/-- The likelihood of the noise mean `θ` as a function of the line of signs. -/
noncomputable def lineLik (m n : ℕ) (θ : ℝ) (s : ℕ → ℤˣ) : ℝ :=
  ∫ H, ∏ i ∈ Finset.range n, (1 + θ * ((((H (fun k : Fin m => s (i + k)) : ℤˣ) : ℤ) : ℝ) *
    ((s (i + m) : ℤˣ) : ℤ))) ∂(Measure.pi fun _ : Fin m → ℤˣ => signLaw 0)

theorem mixLik_eq_lineLik {R : Set ℝ} {m n : ℕ} (θ : ℝ) (ω : Record R m n) :
    mixLik θ ω = lineLik m n θ (lineSign ω) := by
  simp only [mixLik, hiddenLik_eq]
  rfl

/-- The mean excess of the likelihood over `K` does not depend on the magnitude law. -/
theorem integral_excess_eq {R R' : Set ℝ} {m n : ℕ} (ν : Measure R) [IsProbabilityMeasure ν]
    (ν' : Measure R') [IsProbabilityMeasure ν'] (θ K : ℝ) :
    ∫ ω, (mixLik θ ω - min (mixLik θ ω) K) ∂fairLaw m n ν =
      ∫ ω, (mixLik θ ω - min (mixLik θ ω) K) ∂fairLaw m n ν' := by
  simp only [mixLik_eq_lineLik]
  rw [Clocks.integral_fairLaw m n ν fun s => lineLik m n θ s - min (lineLik m n θ s) K,
    Clocks.integral_fairLaw m n ν' fun s => lineLik m n θ s - min (lineLik m n θ s) K]

/-! ### A comparison design -/

/-- The magnitudes one and two. -/
def twoRadii : Set ℝ := {1, 2}

theorem twoRadii_pos (r : ℝ) (hr : r ∈ twoRadii) : 0 < r := by
  rcases hr with h | h
  · rw [h]; norm_num
  · rw [Set.mem_singleton_iff.1 h]; norm_num

/-- The design with the sizes of `d` whose magnitudes are one and two with equal chances. -/
noncomputable def companion (d : WordDesign) : WordDesign :=
  pairDesign d.m d.n d.one_le_m d.two_le_n twoRadii
    ((Set.finite_singleton (2 : ℝ)).insert 1).measurableSet twoRadii_pos (1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨1, Or.inl rfl⟩ ⟨2, Or.inr rfl⟩

theorem secondMoment_companion (d : WordDesign) : secondMoment (companion d).law = 5 / 2 := by
  refine (secondMoment_pairLaw (by norm_num) (by norm_num) _ _).trans ?_
  norm_num

theorem rho_companion (d : WordDesign) : rho (companion d).law = 3 / 2 / √(5 / 2) := by
  rw [rho, secondMoment_companion]
  congr 1
  refine (integral_pairLaw (by norm_num) (by norm_num) _ _ _).trans ?_
  norm_num

theorem rho_companion_mem : 0 < 3 / 2 / √(5 / 2 : ℝ) ∧ 3 / 2 / √(5 / 2 : ℝ) < 1 := by
  have h : 0 < √(5 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨by positivity, (div_lt_one h).2 ?_⟩
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-! ### Uniform integrability of the likelihoods -/

theorem sub_min_le_abs {a b K : ℝ} : a - min a K ≤ |a - min b K| := by
  rcases le_total a K with h | h
  · rw [min_eq_left h, sub_self]; exact abs_nonneg _
  · rw [min_eq_right h]
    exact (sub_le_sub_left (min_le_right b K) a).trans (le_abs_self _)

/-- **The likelihoods are uniformly integrable.** Along every sequence of designs with
`m, n, h → ∞` and `n / 2^m → λ`, for `ε > 0` there is a level `K` such that eventually, for all
`τ ≤ T`, the part of the likelihood above `K` has mean at most `ε`. -/
theorem exists_excess_le (S : GaussianPaths.{u}) {d : ℕ → WordDesign} {lam : ℝ≥0∞}
    (h : IsRegime d lam) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ τ ≤ T,
      ∫ ω, (mixLik (noiseMean (d N).m (d N).n τ) ω -
        min (mixLik (noiseMean (d N).m (d N).n τ) ω) K) ∂fairLaw (d N).m (d N).n (d N).law ≤ ε := by
  have := fun N => (d N).prob
  have := fun N => (companion (d N)).prob
  set d' : ℕ → WordDesign := fun N => companion (d N) with hd'
  have h' : IsRegime d' lam := ⟨h.words, h.length, h.clock, h.density⟩
  set ρ : ℝ := 3 / 2 / √(5 / 2) with hρ
  have hreg : MagRegime atTop (fun N => (d N).m) (fun N => (d N).n) (fun N => (d' N).law) lam ρ
      (factors d' ρ) (cutoff d') := by
    refine magRegime_factors h' rho_companion_mem.1 rho_companion_mem.2 ?_ ?_
    · exact tendsto_const_nhds.congr fun N => (rho_companion (d N)).symm
    · refine hasNegligibleTails_of_le (K₀ := 2) fun N r hr => ?_
      rw [secondMoment_companion]
      rcases hr with h | h
      · rw [h]; norm_num
      · rw [Set.mem_singleton_iff.1 h]; norm_num
  set A : ℝ := Real.exp ((T : ℝ) * T) with hA
  have hA0 : 0 < A := Real.exp_pos _
  set K : ℝ := 2 * A / ε with hK'
  have hK : 0 < K := by positivity
  refine ⟨K, hK, ?_⟩
  by_contra hne
  obtain ⟨U, hU, h1⟩ := exists_ultrafilter_of_not hne
  have h2 : ∀ N, ∃ τ : ℝ≥0, τ ≤ T ∧ ((¬ ∀ τ ≤ T, ∫ ω, (mixLik (noiseMean (d N).m (d N).n τ) ω -
      min (mixLik (noiseMean (d N).m (d N).n τ) ω) K) ∂fairLaw (d N).m (d N).n (d N).law ≤ ε) →
      ε < ∫ ω, (mixLik (noiseMean (d N).m (d N).n τ) ω -
        min (mixLik (noiseMean (d N).m (d N).n τ) ω) K) ∂fairLaw (d N).m (d N).n (d N).law) :=
    fun N => by
      by_cases hN : ∀ τ ≤ T, ∫ ω, (mixLik (noiseMean (d N).m (d N).n τ) ω -
          min (mixLik (noiseMean (d N).m (d N).n τ) ω) K) ∂fairLaw (d N).m (d N).n (d N).law ≤ ε
      · exact ⟨0, zero_le, fun h => absurd hN h⟩
      · push Not at hN
        obtain ⟨τ, h1, h2⟩ := hN
        exact ⟨τ, h1, fun _ => h2⟩
  choose τs hτT hτ using h2
  obtain ⟨τ, hτmem, hlim⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).ultrafilter_le_nhds
    (U.map τs) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.2 (Eventually.of_forall fun N => ⟨zero_le, hτT N⟩))
  have hlim : Tendsto τs U (𝓝 τ) := hlim
  have hF := (hreg.mono hU).follows_alternative S hlim
  have h3 := hF.approx hreg hU hK (half_pos hε)
  have hM : ∫ ω, Real.exp ((τ : ℝ) * gaussEval (lam := lam) S ρ ω none - (τ : ℝ) ^ 2 / 2) ^ 2 ∂S.P ≤
      A := by
    have : ∫ ω, Real.exp ((τ : ℝ) * gaussEval (lam := lam) S ρ ω none - (τ : ℝ) ^ 2 / 2) ^ 2 ∂S.P =
        Real.exp (τ * τ) := by
      rw [← integral_altDensity_mul (S := S) (lam := lam) hreg.rho_mem' τ τ]
      exact integral_congr_ae (ae_of_all _ fun ω => pow_two _)
    rw [this]
    exact Real.exp_le_exp.2 (mul_le_mul hτmem.2 hτmem.2 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
  obtain ⟨N, hN1, hN2⟩ := (h1.and h3).exists
  have h4 := hτ N hN1
  rw [integral_excess_eq (d N).law (d' N).law] at h4
  have fL : Fine fun ω : Record (d' N).radii (d N).m (d N).n =>
      mixLik (noiseMean (d N).m (d N).n (τs N)) ω := fine_mixLik _ measurable_id
  have fb : Fine fun ω : Record (d' N).radii (d N).m (d N).n =>
      min (Real.exp ((τ : ℝ) * recEval (lam := lam) (factors d' ρ N) ω none - (τ : ℝ) ^ 2 / 2)) K :=
    (hF.cyl.comp (f := fun x => min (Real.exp x) K) (by fun_prop)).fine (hreg.fine N) measurable_id
  have h5 := integral_mono (μ := fairLaw (d N).m (d N).n (d' N).law)
    ((fL.sub (fL.min (Fine.const K))).integrable _) ((fL.sub fb).abs.integrable _)
    fun ω => sub_min_le_abs
  have h6 : (∫ ω, Real.exp ((τ : ℝ) * gaussEval (lam := lam) S ρ ω none - (τ : ℝ) ^ 2 / 2) ^ 2 ∂S.P) /
      K ≤ ε / 2 := by
    rw [div_le_iff₀ hK, hK']
    refine hM.trans (le_of_eq ?_)
    field_simp
  linarith [h4.trans_le (h5.trans hN2)]

/-! ### The crash probabilities -/

/-- The sum of the absolute scores is at most `√min(n, h)` times one plus the sum of the squared
scores. -/
theorem sum_abs_score_le {R : Set ℝ} {m n : ℕ} (hh : 0 < pairClock m n) (ω : Record R m n) :
    ∑ t ∈ Finset.range n, |score ω t| ≤
      √(min (n : ℝ) (pairClock m n)) * (1 + ∑ t ∈ Finset.range n, score ω t ^ 2) := by
  set Q := ∑ t ∈ Finset.range n, score ω t ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun t _ => sq_nonneg _
  have h1 : ∑ t ∈ Finset.range n, |score ω t| ≤ √(n : ℝ) * (1 + Q) := by
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun t => |score ω t|)
    simp only [sq_abs, Finset.card_range] at h2
    refine (Real.le_sqrt_of_sq_le h2).trans ?_
    rw [Real.sqrt_mul n.cast_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine (Real.sqrt_le_left (by linarith)).2 ?_
    nlinarith
  have h2 : ∑ t ∈ Finset.range n, |score ω t| ≤ √(pairClock m n) * (1 + Q) := by
    have h3 : ∀ t, |score ω t| ≤ √(pairClock m n) * score ω t ^ 2 := fun t => by
      have h4 := driftCap_mul_score_le (zero_le_one' ℝ) ω t
      have hs := Real.sqrt_pos.2 hh
      rw [driftCap, one_div, one_mul, inv_mul_le_iff₀ hs] at h4
      exact h4
    calc _ ≤ ∑ t ∈ Finset.range n, √(pairClock m n) * score ω t ^ 2 :=
          Finset.sum_le_sum fun t _ => h3 t
      _ = √(pairClock m n) * Q := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  rcases min_choice (n : ℝ) (pairClock m n) with e | e <;> rw [e]
  · exact h1
  · exact h2

/-- **Part (B) of the main theorem.** Let `0 < α < 1` and `ζ > 0`. Along every sequence of designs
with `m, n, h → ∞` and `n / 2^m → λ`, if `M_N / √(v_N min(n, h)) → ∞`, the best power tends to `α`,
uniformly for `τ ≤ T`. -/
theorem no_power_beyond (S : GaussianPaths.{u}) {α ζ : ℝ} (hα : 0 < α ∧ α < 1) (hζ : 0 < ζ)
    {d : ℕ → WordDesign} {lam : ℝ≥0∞} (h : IsRegime d lam)
    (hM : Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 ⊤)) (T : ℝ≥0) :
    Tendsto (fun N => ⨆ τ : Set.Icc (0 : ℝ≥0) T, |(d N).beta α ζ τ - α|) atTop (𝓝 0) := by
  have := fun N => (d N).prob
  have hne : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  suffices key : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ τ ≤ T, (d N).beta α ζ τ ≤ α + ε by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε / 2) (half_pos hε)] with N hN
    have h1 : ⨆ τ : Set.Icc (0 : ℝ≥0) T, |(d N).beta α ζ τ - α| ≤ ε / 2 := ciSup_le fun τ => by
      have h2 := alpha_le_bestPower (m := (d N).m) (n := (d N).n) hα.1.le hα.2.le ζ (d N).law τ
      have h2 : α ≤ (d N).beta α ζ τ := h2
      rw [abs_of_nonneg (sub_nonneg.2 h2)]
      linarith [hN τ τ.2.2]
    have h3 : 0 ≤ ⨆ τ : Set.Icc (0 : ℝ≥0) T, |(d N).beta α ζ τ - α| :=
      Real.iSup_nonneg fun _ => abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]
    linarith
  intro ε hε
  obtain ⟨K, hK, hexc⟩ := exists_excess_le S h T (half_pos hε)
  set A : ℝ := 6 * K * (T + 1) / ε with hA'
  have hA : 0 < A := by have : (0 : ℝ) ≤ T := T.2; positivity
  have hTA : K * (T / A * 3) ≤ ε / 2 := by
    have hT0 : (0 : ℝ) ≤ T := T.2
    rw [hA']
    calc K * (T / (6 * K * (T + 1) / ε) * 3) = ε / 2 * (T / (T + 1)) := by field_simp; ring
      _ ≤ ε / 2 * 1 := by gcongr; exact (div_le_one (by linarith)).2 (by linarith)
      _ = _ := mul_one _
  have hclock : ∀ᶠ N in atTop, (T : ℝ) < √(pairClock (d N).m (d N).n) :=
    (Real.tendsto_sqrt_atTop.comp h.clock).eventually_gt_atTop _
  filter_upwards [hexc, hclock, eventually_sum_sq_le h.clockRegime (fun N => (d N).law),
    hM.eventually_const_lt (ENNReal.ofReal_lt_top (r := A))] with N h1 h2 h3 h4 τ hτ
  have hh : 0 < pairClock (d N).m (d N).n := (d N).h_pos
  have hq : 0 < √(pairClock (d N).m (d N).n) := Real.sqrt_pos.2 hh
  have hv := secondMoment_pos (d N)
  set v := secondMoment (d N).law with hv'
  set μ : ℝ := min ((d N).n : ℝ) (pairClock (d N).m (d N).n) with hμ'
  have hμ : 0 < μ := shortClock_pos (d := d) N
  have hτ' : (τ : ℝ) ≤ T := by exact_mod_cast hτ
  -- a large allowed magnitude
  obtain ⟨r, hr, hrb⟩ : ∃ r ∈ (d N).radii, A * √(v * μ) < r := by
    refine exists_radius (by positivity) ?_
    have hs : 0 < √(v * μ) := Real.sqrt_pos.2 (mul_pos hv hμ)
    have h5 : ENNReal.ofReal A < supRadius (d N).radii / ENNReal.ofReal √(v * μ) := h4
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hs).ne')
      (Or.inl ENNReal.ofReal_ne_top)] at h5
    rwa [ENNReal.ofReal_mul hA.le]
  have hr0 := (d N).radii_pos r hr
  refine (beta_le_crash (d N) hα.1.le hα.2.le hζ.le τ hr).trans ?_
  refine add_le_add_right ?_ α
  set c : ℝ := ∫ x : (d N).radii, (x : ℝ) ∂(d N).law with hc
  have hc0 : 0 ≤ c := (d N).integral_law_nonneg
  have hcv : c ≤ √v := by
    have hm : MemLp (fun x : (d N).radii => (x : ℝ)) 2 (d N).law :=
      (memLp_two_iff_integrable_sq measurable_subtype_coe.aestronglyMeasurable).2 (d N).finite_moment
    refine le_trans (le_of_eq ?_) (integral_abs_le_sqrt hm)
    exact integral_congr_ae (ae_of_all _ fun x => (abs_of_pos ((d N).radii_pos x x.2)).symm)
  set θ := noiseMean (d N).m (d N).n τ with hθ
  have hθ1 : θ < 1 := by
    have h5 : (τ : ℝ) < √(pairClock (d N).m (d N).n) := hτ'.trans_lt h2
    rw [hθ, noiseMean, min_eq_left h5.le, Real.sqrt_lt' one_pos, one_pow, div_lt_one hq]
    exact h5
  set Q : Record (d N).radii (d N).m (d N).n → ℝ := fun ω =>
    ∑ t ∈ Finset.range (d N).n, score ω t ^ 2 with hQ
  have fs' : ∀ t : ℕ, Fine fun ω : Record (d N).radii (d N).m (d N).n => score ω t ^ 2 :=
    fun t => (fine_score t measurable_id).pow 2
  have fQ : Fine Q := Fine.sum _ fun t _ => fs' t
  have hsum : ∀ ω : Record (d N).radii (d N).m (d N).n,
      ∑ t : Fin (d N).n, crashProb c r (drift θ t ω) ≤ T / A * (1 + Q ω) := fun ω => by
    have hs : 0 < √μ := Real.sqrt_pos.2 hμ
    have hsv : 0 < √v := Real.sqrt_pos.2 hv
    have h5 : ∀ t : ℕ, crashProb c r (drift θ t ω) ≤ T / (A * √μ) * |score ω t| := fun t => by
      have h6 : |drift θ t ω| ≤ T * |score ω t| := by
        rw [drift_eq_likStep (noiseMean_mem_Icc (d N).m (d N).n τ).1 hθ1]
        exact (likStep_bounds hh (hτ'.trans h2.le) hθ1 ω t).1.trans
          (mul_le_mul_of_nonneg_right hτ' (abs_nonneg _))
      have h7 : 0 ≤ c * |drift θ t ω| := by positivity
      calc _ ≤ c * |drift θ t ω| / r := div_le_div_of_nonneg_left h7 hr0 (by linarith)
        _ ≤ √v * (T * |score ω t|) / (A * √(v * μ)) := by
          have : 0 < A * √(v * μ) := by positivity
          gcongr
        _ = _ := by rw [Real.sqrt_mul hv.le]; field_simp
    rw [← Finset.sum_range fun t => crashProb c r (drift θ t ω)]
    calc _ ≤ ∑ t ∈ Finset.range (d N).n, T / (A * √μ) * |score ω t| :=
          Finset.sum_le_sum fun t _ => h5 t
      _ = T / (A * √μ) * ∑ t ∈ Finset.range (d N).n, |score ω t| := (Finset.mul_sum _ _ _).symm
      _ ≤ T / (A * √μ) * (√μ * (1 + Q ω)) := by gcongr; exact sum_abs_score_le hh ω
      _ = _ := by field_simp
  have hcp : ∀ (t : ℕ) (ω : Record (d N).radii (d N).m (d N).n),
      0 ≤ crashProb c r (drift θ t ω) := fun t ω => (crashProb_mem hc0 hr0 _).1
  have fc : ∀ t : ℕ, Fine fun ω : Record (d N).radii (d N).m (d N).n =>
      crashProb c r (drift θ t ω) := fun t => by
    have fd : Fine fun ω : Record (d N).radii (d N).m (d N).n => drift θ t ω :=
      fine_drift θ t measurable_id
    have hm : Measurable fun x : ℝ => crashProb c r x := by unfold crashProb; fun_prop
    exact ⟨hm.comp fd.1, 1, fun ω => by
      rw [abs_of_nonneg (hcp t ω)]; exact (crashProb_mem hc0 hr0 _).2⟩
  have fm : Fine fun ω : Record (d N).radii (d N).m (d N).n =>
      min 1 (∑ t : Fin (d N).n, crashProb c r (drift θ t ω)) :=
    (Fine.const 1).min (Fine.sum _ fun t _ => fc t)
  rw [integral_alternativeLaw (d N).law τ fm]
  have fL : Fine fun ω : Record (d N).radii (d N).m (d N).n => mixLik θ ω :=
    fine_mixLik _ measurable_id
  have fE := fL.sub (fL.min (Fine.const K))
  have fG : Fine fun ω => K * (T / A * (1 + Q ω)) :=
    (Fine.const _).mul ((Fine.const _).mul ((Fine.const _).add fQ))
  have pt : ∀ ω : Record (d N).radii (d N).m (d N).n, mixLik θ ω *
      min 1 (∑ t : Fin (d N).n, crashProb c r (drift θ t ω)) ≤
        K * (T / A * (1 + Q ω)) + (mixLik θ ω - min (mixLik θ ω) K) := fun ω => by
    have hL := mixLik_nonneg (noiseMean_mem_Icc (d N).m (d N).n τ) ω
    set L := mixLik θ ω
    set x := ∑ t : Fin (d N).n, crashProb c r (drift θ t ω) with hx
    have hx0 : 0 ≤ x := Finset.sum_nonneg fun t _ => hcp t ω
    have hx1 : x ≤ T / A * (1 + Q ω) := hsum ω
    have a1 : 0 ≤ min L K := le_min hL hK.le
    have a2 : min L K * min 1 x ≤ K * (T / A * (1 + Q ω)) :=
      mul_le_mul (min_le_right _ _) ((min_le_right _ _).trans hx1) (le_min zero_le_one hx0) hK.le
    have a3 : (L - min L K) * min 1 x ≤ L - min L K :=
      mul_le_of_le_one_right (sub_nonneg.2 (min_le_left _ _)) (min_le_left _ _)
    nlinarith
  refine (integral_mono ((fL.mul fm).integrable _) ((fG.add fE).integrable _) pt).trans ?_
  rw [integral_add (fG.integrable _) (fE.integrable _), integral_const_mul, integral_const_mul,
    integral_add (integrable_const _) (fQ.integrable _), integral_const, probReal_univ, one_smul]
  have hQ2 : ∫ ω, Q ω ∂fairLaw (d N).m (d N).n (d N).law ≤ 2 := by
    simp only [hQ]
    rw [integral_finsetSum _ fun t _ => ((fs' t).integrable _)]
    exact h3
  have h8 := h1 τ hτ
  have hT0 : (0 : ℝ) ≤ T := T.2
  have h9 : K * (T / A * (1 + ∫ ω, Q ω ∂fairLaw (d N).m (d N).n (d N).law)) ≤ K * (T / A * 3) := by
    gcongr; linarith
  linarith

end ConditionalDriftTestPower
