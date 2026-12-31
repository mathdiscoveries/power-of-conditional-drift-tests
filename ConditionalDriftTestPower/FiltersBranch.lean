/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersDefs
public import ConditionalDriftTestPower.FiltersGauss
public import ConditionalDriftTestPower.FiltersShift
public import ConditionalDriftTestPower.FiltersInt

/-!
# The size of a filter chosen by an event of the past
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {p : Grid}

open Classical in
/-- Two unit step functions that agree up to a grid time `x₀`, chosen by an event of the past of
`x₀`: the compensated integral has the exponential moments of a standard normal variable. -/
theorem integral_exp_branch {J : Finset (Channel lam)} {F : Finset ℝ} {f f' : Channel lam × ℝ → ℝ}
    (hf : IsStep J F f) (hf' : IsStep J F f') (hp : Adapted p F) (i₀ : Fin (p.size + 1))
    (hff : ∀ z, z.2 ≤ p.time i₀ → f z = f' z) (h1 : ∫ z, f z ^ 2 ∂clockMeasure lam = 1)
    (h1' : ∫ z, f' z ^ 2 ∂clockMeasure lam = 1) (v : StepField S lam p) {E : Set S.Ω}
    (hE : MeasurableSet[S.pastPaths lam (p.time i₀)] E) (θ : ℝ) :
    ∫ ω, Real.exp (θ * if ω ∈ E then (detField S p J f).integral .price ω - drift v J f ω
      else (detField S p J f').integral .price ω - drift v J f' ω) * v.density ω ∂S.P =
      Real.exp (θ ^ 2 / 2) := by
  have hEm : MeasurableSet E := pastPaths_le S lam _ E hE
  set a := (shiftField v J F f hf θ).density with ha
  set a' := (shiftField v J F f' hf' θ).density with ha'
  have hai : Integrable a S.P := (memLp_density _).integrable one_le_two
  have hai' : Integrable a' S.P := (memLp_density _).integrable one_le_two
  have hc : ∫ ω, Eᶜ.indicator (fun _ => (1 : ℝ)) ω * a' ω ∂S.P =
      ∫ ω, Eᶜ.indicator (fun _ => (1 : ℝ)) ω * a ω ∂S.P := by
    refine integral_past_mul_density _ _ i₀ (fun i hi z ω => ?_)
      (Measurable.indicator measurable_const hE.compl) ⟨1, fun ω => ?_⟩
    · show v.coeff i z ω + θ * stepCoeff p f' i z = v.coeff i z ω + θ * stepCoeff p f i z
      have : p.time i.succ ≤ p.time i₀ :=
        p.time_strictMono.monotone (Fin.castSucc_lt_iff_succ_le.1 hi)
      simp only [stepCoeff, hff (_, p.time i.succ) this]
    · by_cases h : ω ∈ Eᶜ
      · rw [Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h]; simp
  have hb : ∀ (B : Set S.Ω) (k : S.Ω → ℝ),
      (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * k ω) = B.indicator k := by
    intro B k
    ext ω
    by_cases h : ω ∈ B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [hb, hb] at hc
  have hsum : ∫ ω, (E.indicator a ω + Eᶜ.indicator a' ω) ∂S.P = 1 := by
    rw [integral_add (hai.indicator hEm) (hai'.indicator hEm.compl), hc,
      ← integral_add (hai.indicator hEm) (hai.indicator hEm.compl), ← integral_density
      (shiftField v J F f hf θ)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact congrFun (Set.indicator_self_add_compl E a) ω
  have key : ∀ ω, Real.exp (θ * if ω ∈ E then (detField S p J f).integral .price ω - drift v J f ω
      else (detField S p J f').integral .price ω - drift v J f' ω) * v.density ω =
        Real.exp (θ ^ 2 / 2) * (E.indicator a ω + Eᶜ.indicator a' ω) := by
    intro ω
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h), ite_eq_left h, ha,
        shiftField_density hf hp, h1, add_zero, mul_left_comm, ← Real.exp_add, mul_comm]
      congr 2
      ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h), ite_eq_right h, ha',
        shiftField_density hf' hp, h1', zero_add, mul_left_comm, ← Real.exp_add, mul_comm]
      congr 2
      ring
  simp only [key]
  rw [integral_const_mul, hsum, mul_one]

theorem branchTest_mem (ζ b : ℝ) (E : Set S.Ω) (g g' : Channel lam × ℝ → ℝ) (ω : S.Ω) :
    0 ≤ branchTest S ζ lam b E g g' ω ∧ branchTest S ζ lam b E g g' ω ≤ 1 := by
  rw [branchTest]
  split_ifs <;> simp

theorem aestronglyMeasurable_branchTest (ζ b : ℝ) {E : Set S.Ω} (hE : MeasurableSet E)
    (g g' : Channel lam × ℝ → ℝ) :
    AEStronglyMeasurable (branchTest S ζ lam b E g g') S.P := by
  have h : ∀ k : Channel lam × ℝ → ℝ, NullMeasurableSet
      {ω | normalQuantile (1 - b) < filterInt S lam k ω - filterCost ζ lam k} S.P := fun k =>
    ((Lp.aestronglyMeasurable (filterInt S lam k)).aemeasurable.sub_const _).nullMeasurableSet_preimage
      measurableSet_Ioi
  have h2 := (hE.nullMeasurableSet.inter (h g)).union (hE.compl.nullMeasurableSet.inter (h g'))
  have h3 : branchTest S ζ lam b E g g' = Set.indicator
      ((E ∩ {ω | normalQuantile (1 - b) < filterInt S lam g ω - filterCost ζ lam g}) ∪
        (Eᶜ ∩ {ω | normalQuantile (1 - b) < filterInt S lam g' ω - filterCost ζ lam g'}))
      fun _ => 1 := by
    ext ω
    classical
    rw [branchTest, Set.indicator_apply]
    congr 1
  rw [h3]
  exact (aemeasurable_const.indicator₀ h2).aestronglyMeasurable

/-- The size bound for step functions. -/
theorem branch_step_le {ζ : ℝ} {b : ℝ} (hb : 0 < b ∧ b < 1) {x₀ : ℝ}
    (hx : x₀ ∈ Set.Icc (0 : ℝ) 1) {E : Set S.Ω} (hE : MeasurableSet[S.pastPaths lam x₀] E)
    (hζ : 0 ≤ ζ) {f f' : Channel lam × ℝ → ℝ} (hf : IsStepFun f) (hf' : IsStepFun f')
    (h1 : IsUnitFilter lam f) (h1' : IsUnitFilter lam f') (hff : ∀ z, z.2 ≤ x₀ → f z = f' z)
    (u w : SimpleField S lam) (hu : u.IsBounded ζ) :
    ∫ ω, branchTest S ζ lam b E f f' ω * nullDensity u w ω ∂S.P ≤ b := by
  classical
  obtain ⟨J, F, hF, hxF, hs, hs'⟩ := hf.common hf' {x₀} (by simpa using hx)
  obtain ⟨p, v, hp, hvd, hvb⟩ := exists_stepField u w F hF
  obtain ⟨i₀, rfl⟩ := hp x₀ (hxF (by simp))
  have hEm : MeasurableSet E := pastPaths_le S lam _ E hE
  have hd : nullDensity u w = v.density := funext fun ω => (hvd ω).symm
  rw [hd]
  have hvi : Integrable v.density S.P := (memLp_density v).integrable one_le_two
  set Y : S.Ω → ℝ := fun ω => if ω ∈ E then (detField S p J f).integral .price ω - drift v J f ω
      else (detField S p J f').integral .price ω - drift v J f' ω with hY
  have hYm : Measurable Y := Measurable.ite hEm
    ((measurable_detField_integral J f _).sub (measurable_drift v J f))
    ((measurable_detField_integral J f' _).sub (measurable_drift v J f'))
  have ht := integral_tail_of_mgf (P := S.P) (Z := v.density) (Y := Y)
    (fun ω => (Real.exp_pos _).le) hvi hYm.aemeasurable
    (fun θ => integral_exp_branch hs hs' hp i₀ hff h1.2 h1'.2 v hE θ) (normalQuantile (1 - b))
  rw [normalCDF_normalQuantile (by linarith [hb.2]) (by linarith [hb.1]), sub_sub_cancel] at ht
  refine le_trans ?_ ht.le
  have hbd : ∀ {G : S.Ω → ℝ}, AEStronglyMeasurable G S.P → (∀ ω, 0 ≤ G ω ∧ G ω ≤ 1) →
      Integrable (fun ω => G ω * v.density ω) S.P := fun hG h01 =>
    hvi.bdd_mul (c := 1) hG (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 ω).1]; exact (h01 ω).2)
  refine integral_mono_ae (hbd (aestronglyMeasurable_branchTest ζ b hEm f f')
    (branchTest_mem ζ b E f f')) (hbd ?_ fun ω => ?_) ?_
  · exact (measurable_const.indicator (hYm measurableSet_Ioi)).aestronglyMeasurable
  · by_cases h : ω ∈ {ω | normalQuantile (1 - b) < Y ω}
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  have hc := fun i j ω => hvb ζ hζ hu i j ω
  filter_upwards [wint_single_step (S := S) hs hp .price, wint_single_step (S := S) hs' hp .price]
    with ω h2 h3
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [single_price] at h2 h3
  by_cases h : ω ∈ {ω | normalQuantile (1 - b) < Y ω}
  · rw [Set.indicator_of_mem h]; exact (branchTest_mem ζ b E f f' ω).2
  · rw [Set.indicator_of_notMem h, branchTest, ite_eq_right]
    rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
    · refine h (h5.trans_le ?_)
      simp only [hY, ite_eq_left h4]
      rw [filterInt, h2]
      exact sub_le_sub_left (drift_le hs hp v hc ω) _
    · refine h (h5.trans_le ?_)
      simp only [hY, ite_eq_right h4]
      rw [filterInt, h3]
      exact sub_le_sub_left (drift_le hs' hp v hc ω) _

theorem abs_driftBound_le (ζ : ℝ) (lam : ℝ≥0∞) (j : ℕ) : |driftBound ζ lam j| ≤ |ζ| := by
  rw [driftBound]
  split_ifs
  · exact le_rfl
  · simp
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [abs_div, Nat.abs_cast]
      exact div_le_self (abs_nonneg _) (by exact_mod_cast hj)

theorem measurable_driftBound (ζ : ℝ) (lam : ℝ≥0∞) :
    Measurable fun z : Channel lam × ℝ => driftBound ζ lam z.1.1 :=
  (Measurable.of_discrete (f := fun j : Channel lam => driftBound ζ lam j.1)).comp measurable_fst

theorem integrable_cost (ζ : ℝ) {g : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam)) :
    Integrable (fun z => driftBound ζ lam z.1.1 * |g z|) (clockMeasure lam) :=
  (hg.integrable one_le_two).abs.bdd_mul (c := |ζ|) (measurable_driftBound ζ lam).aestronglyMeasurable
    (ae_of_all _ fun z => abs_driftBound_le ζ lam z.1.1)

/-- The cost is continuous in mean square. -/
theorem tendsto_filterCost (ζ : ℝ) {f : ℕ → Channel lam × ℝ → ℝ} {g : Channel lam × ℝ → ℝ}
    (hf : ∀ k, MemLp (f k) 2 (clockMeasure lam)) (hg : MemLp g 2 (clockMeasure lam))
    (h : Tendsto (fun k => eLpNorm (fun z => f k z - g z) 2 (clockMeasure lam)) atTop (𝓝 0)) :
    Tendsto (fun k => filterCost ζ lam (f k)) atTop (𝓝 (filterCost ζ lam g)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h2 : Tendsto (fun k => |ζ| * (eLpNorm (fun z => f k z - g z) 2 (clockMeasure lam)).toReal)
      atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul |ζ|
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h2
  have hd := (hf k).sub hg
  have hd1 : Integrable (fun z => f k z - g z) (clockMeasure lam) := hd.integrable one_le_two
  rw [Real.dist_eq, filterCost, filterCost, ← integral_sub (integrable_cost ζ (hf k))
    (integrable_cost ζ hg), ← Real.norm_eq_abs]
  calc _ ≤ ∫ z, |ζ| * |f k z - g z| ∂clockMeasure lam := by
        refine norm_integral_le_of_norm_le (hd1.abs.const_mul _) (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact mul_le_mul (abs_driftBound_le ζ lam _) (abs_abs_sub_abs_le_abs_sub _ _)
          (abs_nonneg _) (abs_nonneg _)
    _ = |ζ| * ∫ z, |f k z - g z| ∂clockMeasure lam := integral_const_mul _ _
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ζ)
        have h3 : ∫ z, |f k z - g z| ∂clockMeasure lam =
            (eLpNorm (fun z => f k z - g z) 1 (clockMeasure lam)).toReal := by
          rw [eLpNorm_one_eq_lintegral_enorm hd1.aestronglyMeasurable]
          exact integral_norm_eq_lintegral_enorm hd1.aestronglyMeasurable
        rw [h3]
        exact ENNReal.toReal_mono hd.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

/-- Mean-square convergence of filters gives almost sure convergence of their integrals along a
subsequence. -/
theorem exists_subseq_filterInt {f : ℕ → Channel lam × ℝ → ℝ} {g : Channel lam × ℝ → ℝ}
    (hf : ∀ k, MemLp (f k) 2 (clockMeasure lam)) (hg : MemLp g 2 (clockMeasure lam))
    (h : Tendsto (fun k => eLpNorm (fun z => f k z - g z) 2 (clockMeasure lam)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂S.P,
      Tendsto (fun k => filterInt S lam (f (ns k)) ω) atTop (𝓝 (filterInt S lam g ω)) := by
  refine (tendstoInMeasure_of_tendsto_eLpNorm (f := fun k => ⇑(filterInt S lam (f k)))
    (g := filterInt S lam g) two_ne_zero ?_).exists_seq_tendsto_ae
  refine h.congr fun k => ?_
  exact (eLpNorm_price_sub (S := S) (hf k) hg).symm

/-- Choosing between two unit filters that agree almost everywhere up to time `x₀ ∈ [0, 1]`, by an
event of the past of `x₀`, keeps the size at most `b`. -/
theorem branch_le {ζ : ℝ} (hζ : 0 ≤ ζ) {b : ℝ} (hb : 0 < b ∧ b < 1)
    {x₀ : ℝ} (hx : x₀ ∈ Set.Icc (0 : ℝ) 1) {E : Set S.Ω}
    (hE : MeasurableSet[S.pastPaths lam x₀] E) {g g' : Channel lam × ℝ → ℝ}
    (hg : IsUnitFilter lam g) (hg' : IsUnitFilter lam g')
    (hgg : ∀ᵐ z ∂clockMeasure lam, z.2 ≤ x₀ → g z = g' z) (u w : SimpleField S lam)
    (hu : u.IsBounded ζ) :
    ∫ ω, branchTest S ζ lam b E g g' ω * nullDensity u w ω ∂S.P ≤ b := by
  have hEm : MeasurableSet E := pastPaths_le S lam _ E hE
  choose f f' hf hf' h1 h1' hff hn hn' using fun k : ℕ =>
    exists_step_pair hg hg' hx hgg (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  have ht := tendsto_of_le_ofReal hn
  have ht' := tendsto_of_le_ofReal hn'
  obtain ⟨ns, hns, ha⟩ := exists_subseq_filterInt (S := S) (fun k => (h1 k).1) hg.1 ht
  obtain ⟨ms, hms, ha'⟩ := exists_subseq_filterInt (S := S) (fun k => (h1' (ns k)).1) hg'.1
    (ht'.comp hns.tendsto_atTop)
  have hc := (tendsto_filterCost ζ (fun k => (h1 k).1) hg.1 ht).comp
    (hns.comp hms).tendsto_atTop
  have hc' := (tendsto_filterCost ζ (fun k => (h1' k).1) hg'.1 ht').comp
    (hns.comp hms).tendsto_atTop
  have hZ0 : ∀ ω, 0 ≤ nullDensity u w ω := fun ω => (Real.exp_pos _).le
  have hZi : Integrable (nullDensity u w) S.P := (memLp_nullDensity u w).integrable one_le_two
  have hi : ∀ k k' : Channel lam × ℝ → ℝ,
      Integrable (fun ω => branchTest S ζ lam b E k k' ω * nullDensity u w ω) S.P := fun k k' =>
    hZi.bdd_mul (c := 1) (aestronglyMeasurable_branchTest ζ b hEm k k') (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (branchTest_mem ζ b E k k' ω).1]
      exact (branchTest_mem ζ b E k k' ω).2)
  refine integral_le_of_ae_tendsto
    (G := fun k ω => branchTest S ζ lam b E (f (ns (ms k))) (f' (ns (ms k))) ω * nullDensity u w ω)
    (fun ω => mul_nonneg (branchTest_mem ζ b E g g' ω).1 (hZ0 ω)) (hi g g').aestronglyMeasurable
    (fun k ω => mul_nonneg (branchTest_mem ζ b E _ _ ω).1 (hZ0 ω)) (fun k => hi _ _)
    (fun k => branch_step_le hb hx hE hζ (hf _) (hf' _) (h1 _) (h1' _) (hff _) u w hu) ?_
  filter_upwards [ha, ha'] with ω h2 h3 ε hε
  have h2' := (h2.comp hms.tendsto_atTop).sub hc
  have h3' := h3.sub hc'
  have key : ∀ᶠ k in atTop, branchTest S ζ lam b E g g' ω ≤
      branchTest S ζ lam b E (f (ns (ms k))) (f' (ns (ms k))) ω := by
    by_cases h : (ω ∈ E ∧ normalQuantile (1 - b) < filterInt S lam g ω - filterCost ζ lam g) ∨
      (ω ∉ E ∧ normalQuantile (1 - b) < filterInt S lam g' ω - filterCost ζ lam g')
    · have e : branchTest S ζ lam b E g g' ω = 1 := by rw [branchTest, ite_eq_left h]
      rw [e]
      rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · filter_upwards [h2'.eventually (lt_mem_nhds h5)] with k hk
        rw [branchTest, ite_eq_left (Or.inl ⟨h4, hk⟩)]
      · filter_upwards [h3'.eventually (lt_mem_nhds h5)] with k hk
        rw [branchTest, ite_eq_left (Or.inr ⟨h4, hk⟩)]
    · have e : branchTest S ζ lam b E g g' ω = 0 := by rw [branchTest, ite_eq_right h]
      rw [e]
      exact Eventually.of_forall fun k => (branchTest_mem ζ b E _ _ ω).1
  filter_upwards [key] with k hk
  have := mul_le_mul_of_nonneg_right hk (hZ0 ω)
  linarith

end ConditionalDriftTestPower.Filters
