/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.CurveMetric
public import ConditionalDriftTestPower.Functional

/-!
# Limits of sets of power curves
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

theorem curveDist_nonneg (p q : C(ℝ≥0, ℝ)) : 0 ≤ curveDist p q := by
  rw [curveDist_eq]
  exact tsum_nonneg fun l => mul_nonneg (by positivity) (curveSup_nonneg _ _ _)

theorem curveDist_comm (p q : C(ℝ≥0, ℝ)) : curveDist p q = curveDist q p := by
  simp only [curveDist, abs_sub_comm (p _)]

theorem curveDist_self (p : C(ℝ≥0, ℝ)) : curveDist p p = 0 := by
  simp [curveDist]

theorem curveDist_triangle {p q r : C(ℝ≥0, ℝ)} (hp : p ∈ curveSpace) (hq : q ∈ curveSpace)
    (hr : r ∈ curveSpace) : curveDist p r ≤ curveDist p q + curveDist q r := by
  simp only [curveDist_eq]
  rw [← (summable_curveDist hp hq).tsum_add (summable_curveDist hq hr)]
  refine (summable_curveDist hp hr).tsum_le_tsum (fun l => ?_)
    ((summable_curveDist hp hq).add (summable_curveDist hq hr))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (curveSup_le fun τ hτ => ?_) (by positivity)
  exact (abs_sub_le _ (q τ) _).trans
    (add_le_add (abs_sub_le_curveSup hp hq l hτ) (abs_sub_le_curveSup hq hr l hτ))

theorem curveDist_le_one {p q : C(ℝ≥0, ℝ)} (hp : p ∈ curveSpace) (hq : q ∈ curveSpace) :
    curveDist p q ≤ 1 := by
  rw [curveDist_eq]
  calc _ ≤ ∑' l : ℕ, (1 / 2 : ℝ) ^ (l + 1) :=
        (summable_curveDist hp hq).tsum_le_tsum (fun l => mul_le_of_le_one_right (by positivity)
          (curveSup_le fun τ _ => abs_sub_le_one hp hq τ)) summable_weights
    _ = 1 := by simp only [pow_succ]; rw [tsum_mul_right, tsum_geometric_two]; norm_num

theorem isClosed_curveSpace : IsClosed curveSpace := by
  have : curveSpace = ⋂ τ, {p : C(ℝ≥0, ℝ) | 0 ≤ p τ ∧ p τ ≤ 1} := by
    ext p; simp [curveSpace]
  rw [this]
  exact isClosed_iInter fun τ => (isClosed_Icc (a := (0 : ℝ)) (b := 1)).preimage
    (continuous_eval_const τ)

theorem convex_curveSpace : Convex ℝ curveSpace := by
  intro p hp q hq a b ha hb hab τ
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (hp τ).1) (mul_nonneg hb (hq τ).1), ?_⟩
  calc a * p τ + b * q τ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hp τ).2 ha) (mul_le_mul_of_nonneg_left (hq τ).2 hb)
    _ = 1 := by rw [mul_one, mul_one, hab]

/-- A curve that is close to `q` on a long window is close to `q` in the topology of curves. -/
theorem exists_window {q : C(ℝ≥0, ℝ)} (_hq : q ∈ curveSpace) {W : Set C(ℝ≥0, ℝ)} (hW : W ∈ 𝓝 q) :
    ∃ (T : ℝ≥0) (e : ℝ), 0 < e ∧ ∀ p ∈ curveSpace, (∀ τ ≤ T, |p τ - q τ| ≤ e) → p ∈ W := by
  by_contra hne
  push Not at hne
  have h : ∀ k : ℕ, ∃ p ∈ curveSpace, (∀ τ ≤ (k : ℝ≥0), |p τ - q τ| ≤ 1 / ((k : ℝ) + 1)) ∧ p ∉ W :=
    fun k => hne k _ (by positivity)
  choose p hp hpq hpW using h
  have hlim : Tendsto p atTop (𝓝 q) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    obtain ⟨b, hb⟩ := hK.bddAbove
    obtain ⟨l, hl⟩ := exists_nat_ge b
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop l,
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with k hk hk' τ hτ
    rw [dist_comm, Real.dist_eq]
    exact (hpq k τ (((hb hτ).trans hl).trans (by exact_mod_cast hk))).trans_lt hk'
  obtain ⟨k, hk⟩ := (hlim.eventually hW).exists
  exact hpW k hk

/-- The sets `A` and `B` of curves are within `r` of each other. -/
def Within (r : ℝ) (A B : Set C(ℝ≥0, ℝ)) : Prop :=
  (∀ p ∈ A, ∃ q ∈ B, curveDist p q ≤ r) ∧ ∀ q ∈ B, ∃ p ∈ A, curveDist p q ≤ r

theorem Within.symm {r : ℝ} {A B : Set C(ℝ≥0, ℝ)} (h : Within r A B) : Within r B A :=
  ⟨fun q hq => by simpa only [curveDist_comm] using h.2 q hq,
    fun p hp => by simpa only [curveDist_comm] using h.1 p hp⟩

theorem Within.trans {r s : ℝ} {A B C : Set C(ℝ≥0, ℝ)} (hA : A ⊆ curveSpace) (hB : B ⊆ curveSpace)
    (hC : C ⊆ curveSpace) (h : Within r A B) (h' : Within s B C) : Within (r + s) A C := by
  constructor
  · intro p hp
    obtain ⟨q, hq, h1⟩ := h.1 p hp
    obtain ⟨c, hc, h2⟩ := h'.1 q hq
    exact ⟨c, hc, (curveDist_triangle (hA hp) (hB hq) (hC hc)).trans (add_le_add h1 h2)⟩
  · intro c hc
    obtain ⟨q, hq, h2⟩ := h'.2 c hc
    obtain ⟨p, hp, h1⟩ := h.2 q hq
    exact ⟨p, hp, (curveDist_triangle (hA hp) (hB hq) (hC hc)).trans (add_le_add h1 h2)⟩

theorem tendsto_curveHausdorff_iff {ι : Type*} {l : Filter ι} {A : ι → Set C(ℝ≥0, ℝ)}
    {B : Set C(ℝ≥0, ℝ)} :
    Tendsto (fun i => curveHausdorff (A i) B) l (𝓝 0) ↔ ∀ r : ℝ, 0 < r → ∀ᶠ i in l, Within r (A i) B := by
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h r hr
    filter_upwards [h (ENNReal.ofReal (r / 2)) (by simpa using hr)] with i hi
    have hlt : curveHausdorff (A i) B < ENNReal.ofReal r :=
      hi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 (half_lt_self hr))
    simp only [curveHausdorff, iInf_lt_iff] at hlt
    obtain ⟨s, hs, hsr⟩ := hlt
    have hs' : (s : ℝ) ≤ r := by
      rw [← ENNReal.ofReal_coe_nnreal] at hsr
      exact ((ENNReal.ofReal_lt_ofReal_iff hr).1 hsr).le
    exact ⟨fun p hp => let ⟨q, hq, h⟩ := hs.1 p hp; ⟨q, hq, h.trans hs'⟩,
      fun q hq => let ⟨p, hp, h⟩ := hs.2 q hq; ⟨p, hp, h.trans hs'⟩⟩
  · intro h ε hε
    obtain ⟨s, hs0, hsε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    filter_upwards [h s (by exact_mod_cast hs0)] with i hi
    exact (iInf₂_le s hi).trans hsε.le

/-- Convergence of sets of curves along a filter: limits along ultrafilters of curves of `A i`
exist and lie in `B`, and each curve of `B` is approached. -/
structure SetLim {ι : Type*} (l : Filter ι) (A : ι → Set C(ℝ≥0, ℝ)) (B : Set C(ℝ≥0, ℝ)) :
    Prop where
  outer : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∀ p : ι → C(ℝ≥0, ℝ),
    (∀ᶠ i in (U : Filter ι), p i ∈ A i) → ∃ q ∈ B, Tendsto p U (𝓝 q)
  inner : ∀ q ∈ B, ∀ W ∈ 𝓝 q, ∀ᶠ i in l, ∃ p ∈ A i, p ∈ W

section
variable {ι : Type*} {l : Filter ι} {A : ι → Set C(ℝ≥0, ℝ)} {B : Set C(ℝ≥0, ℝ)}

theorem exists_ultrafilter_of_not {P : ι → Prop} (h : ¬ ∀ᶠ i in l, P i) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l ∧ ∀ᶠ i in (U : Filter ι), ¬ P i := by
  have h1 : ∃ᶠ i in l, ¬ P i := not_eventually.1 h
  have : NeBot (l ⊓ 𝓟 {i | ¬ P i}) := frequently_mem_iff_neBot.1 h1
  exact ⟨Ultrafilter.of _, (Ultrafilter.of_le _).trans inf_le_left,
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)⟩

theorem curveDist_tendsto {p : ι → C(ℝ≥0, ℝ)} {q : C(ℝ≥0, ℝ)} (hp : ∀ᶠ i in l, p i ∈ curveSpace)
    (hq : q ∈ curveSpace) (h : Tendsto p l (𝓝 q)) :
    Tendsto (fun i => curveDist (p i) q) l (𝓝 0) := by
  classical
  have h' : Tendsto (fun i => if p i ∈ curveSpace then p i else q) l (𝓝 q) :=
    h.congr' (hp.mono fun i hi => (ite_eq_left hi).symm)
  refine ((tendsto_iff_curveDist (fun i => ?_) hq).1 h').congr' (hp.mono fun i hi => by
    simp only [hi, ite_true])
  split_ifs with hi
  exacts [hi, hq]

theorem ball_mem_nhds {q : C(ℝ≥0, ℝ)} (hq : q ∈ curveSpace) {r : ℝ} (hr : 0 < r) :
    {p : C(ℝ≥0, ℝ) | p ∈ curveSpace → curveDist p q < r} ∈ 𝓝 q := by
  by_contra hW
  obtain ⟨V, hV, h7⟩ := exists_ultrafilter_of_not (l := 𝓝 q)
    (P := fun p => p ∈ curveSpace → curveDist p q < r) hW
  have h7 : ∀ᶠ p in (V : Filter C(ℝ≥0, ℝ)), p ∈ curveSpace ∧ r ≤ curveDist p q :=
    h7.mono fun p hp => by push Not at hp; exact hp
  have h8 := curveDist_tendsto (l := (V : Filter C(ℝ≥0, ℝ))) (p := id)
    (h7.mono fun p hp => hp.1) hq (tendsto_id'.2 hV)
  obtain ⟨p, hp, hp'⟩ := (h7.and (h8.eventually (gt_mem_nhds hr))).exists
  exact absurd hp.2 (not_le.2 hp')

theorem exists_nearest (hc : IsCompact B) (hne : B.Nonempty) (hB : B ⊆ curveSpace)
    {p : C(ℝ≥0, ℝ)} (hp : p ∈ curveSpace) :
    ∃ q ∈ B, ∀ q' ∈ B, curveDist p q ≤ curveDist p q' := by
  obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn hne (f := fun q => curveDist p q) (by
    intro q hq
    rw [ContinuousWithinAt, tendsto_iff_ultrafilter]
    intro V hV
    have hVB : ∀ᶠ q' in (V : Filter C(ℝ≥0, ℝ)), q' ∈ B :=
      (hV.trans inf_le_right) (mem_principal_self _)
    have h2 := curveDist_tendsto (l := (V : Filter C(ℝ≥0, ℝ))) (p := id)
      (hVB.mono fun q' h => hB h) (hB hq) (tendsto_id'.2 (hV.trans inf_le_left))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hVB.mono fun q' h => ?_) h2
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    have h3 := curveDist_triangle hp (hB hq) (hB h)
    have h4 := curveDist_triangle hp (hB h) (hB hq)
    rw [curveDist_comm q] at h3
    exact ⟨by simp only [id]; linarith, by simp only [id]; linarith⟩)
  exact ⟨q, hq, fun q' hq' => hmin hq'⟩

theorem SetLim.within (h : SetLim l A B) (hA : ∀ i, A i ⊆ curveSpace) (hB : B ⊆ curveSpace)
    (hc : IsCompact B) {r : ℝ} (hr : 0 < r) : ∀ᶠ i in l, Within r (A i) B := by
  refine Filter.Eventually.and ?_ ?_
  · by_contra hne
    obtain ⟨U, hU, h1⟩ := exists_ultrafilter_of_not hne
    have h2 : ∀ᶠ i in (U : Filter ι), ∃ p, p ∈ A i ∧ ∀ q ∈ B, r < curveDist p q :=
      h1.mono fun i hi => by push Not at hi; exact hi
    obtain ⟨p, hp⟩ := Filter.skolem.1 h2
    obtain ⟨q, hq, hlim⟩ := h.outer U hU p (hp.mono fun i hi => hi.1)
    have h3 := curveDist_tendsto (hp.mono fun i hi => hA i hi.1) (hB hq) hlim
    obtain ⟨i, hi, hi'⟩ := (hp.and (h3.eventually (gt_mem_nhds hr))).exists
    exact absurd (hi.2 q hq) (not_lt.2 hi'.le)
  · by_contra hne
    obtain ⟨U, hU, h1⟩ := exists_ultrafilter_of_not hne
    have h2 : ∀ᶠ i in (U : Filter ι), ∃ q, q ∈ B ∧ ∀ p ∈ A i, r < curveDist p q :=
      h1.mono fun i hi => by push Not at hi; exact hi
    obtain ⟨q, hq⟩ := Filter.skolem.1 h2
    obtain ⟨q', hq', hlim⟩ := hc.ultrafilter_le_nhds (U.map q) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.2 (hq.mono fun i hi => hi.1))
    have hlim : Tendsto q U (𝓝 q') := hlim
    have h3 := curveDist_tendsto (hq.mono fun i hi => hB hi.1) (hB hq') hlim
    have hW := ball_mem_nhds (hB hq') (half_pos hr)
    obtain ⟨i, ⟨hi, p, hp, hpW⟩, hi'⟩ :=
      ((hq.and (hU (h.inner q' hq' _ hW))).and (h3.eventually (gt_mem_nhds (half_pos hr)))).exists
    have h9 := hi.2 p hp
    have h10 := curveDist_triangle (hA i hp) (hB hq') (hB hi.1)
    rw [curveDist_comm q'] at h10
    linarith [hpW (hA i hp)]

theorem SetLim.of_within (hA : ∀ i, A i ⊆ curveSpace) (hB : B ⊆ curveSpace) (hc : IsCompact B)
    (h : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, Within r (A i) B) : SetLim l A B := by
  constructor
  · intro U hU p hp
    have hne : B.Nonempty := by
      obtain ⟨i, hi, hi'⟩ := (hp.and (hU (h 1 one_pos))).exists
      obtain ⟨q, hq, -⟩ := hi'.1 _ hi
      exact ⟨q, hq⟩
    obtain ⟨q, hq⟩ := Filter.skolem.1 (hp.mono fun i hi => exists_nearest hc hne hB (hA i hi))
    obtain ⟨q', hq', hlim⟩ := hc.ultrafilter_le_nhds (U.map q) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.2 (hq.mono fun i hi => hi.1))
    have hlim : Tendsto q U (𝓝 q') := hlim
    refine ⟨q', hq', ?_⟩
    have h3 := curveDist_tendsto (hq.mono fun i hi => hB hi.1) (hB hq') hlim
    classical
    have h5 : Tendsto (fun i => curveDist (if p i ∈ curveSpace then p i else q') q') U (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hp, hq, hU (h (ε / 2) (half_pos hε)),
        h3.eventually (gt_mem_nhds (half_pos hε))] with i hi hqi hi' hi''
      have hpi := hA i hi
      simp only [hpi, ite_true]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (curveDist_nonneg _ _)]
      obtain ⟨b, hb, hb'⟩ := hi'.1 _ hi
      have := curveDist_triangle hpi (hB hqi.1) (hB hq')
      linarith [hqi.2 b hb]
    have h6 := (tendsto_iff_curveDist (fun i => by split_ifs with hi; exacts [hi, hB hq'])
      (hB hq')).2 h5
    exact h6.congr' (hp.mono fun i hi => by simp only [hA i hi, ite_true])
  · intro q hq W hW
    obtain ⟨T, e, he, hWe⟩ := exists_window (hB hq) hW
    obtain ⟨L, hL⟩ := exists_nat_ge T
    filter_upwards [h (e / 2 ^ (L + 1)) (by positivity)] with i hi
    obtain ⟨p, hp, hpq⟩ := hi.2 q hq
    refine ⟨p, hp, hWe p (hA i hp) fun τ hτ => ?_⟩
    refine (abs_sub_le_curveSup (hA i hp) (hB hq) L ((hτ.trans hL).trans (by simp))).trans
      ((curveSup_le_curveDist (hA i hp) (hB hq) L).trans ?_)
    calc (2 : ℝ) ^ (L + 1) * curveDist p q ≤ 2 ^ (L + 1) * (e / 2 ^ (L + 1)) := by gcongr
      _ = e := by field_simp

/-- Each curve of the limit set is the limit of curves of the sets. -/
theorem SetLim.exists_seq (h : SetLim l A B) (hA : ∀ i, A i ⊆ curveSpace) (hB : B ⊆ curveSpace)
    (hc : ∀ i, IsCompact (A i)) (hne : ∀ i, (A i).Nonempty) {q : C(ℝ≥0, ℝ)} (hq : q ∈ B) :
    ∃ p : ι → C(ℝ≥0, ℝ), (∀ i, p i ∈ A i) ∧ Tendsto p l (𝓝 q) := by
  choose p hp hmin using fun i => exists_nearest (hc i) (hne i) (hA i) (hB hq)
  refine ⟨p, hp, tendsto_def.2 fun W hW => ?_⟩
  obtain ⟨W', hW', hlt⟩ : ∃ W' ∈ 𝓝 q, ∀ x ∈ curveSpace, (∃ y ∈ W', y ∈ curveSpace ∧
      curveDist q x ≤ curveDist q y) → x ∈ W := by
    obtain ⟨T, e, he, hWe⟩ := exists_window (hB hq) hW
    obtain ⟨L, hL⟩ := exists_nat_ge T
    refine ⟨_, ball_mem_nhds (hB hq) (show (0 : ℝ) < e / 2 ^ (L + 1) by positivity), ?_⟩
    · rintro x hx ⟨y, hy, hyc, hxy⟩
      refine hWe x hx fun τ hτ => ?_
      refine (abs_sub_le_curveSup hx (hB hq) L ((hτ.trans hL).trans (by simp))).trans
        ((curveSup_le_curveDist hx (hB hq) L).trans ?_)
      have := hy hyc
      rw [curveDist_comm] at hxy
      rw [curveDist_comm] at this
      calc (2 : ℝ) ^ (L + 1) * curveDist x q ≤ 2 ^ (L + 1) * (e / 2 ^ (L + 1)) := by
            gcongr; exact hxy.trans this.le
        _ = e := by field_simp
  filter_upwards [h.inner q hq W' hW'] with i ⟨y, hy, hyW⟩
  exact hlt _ (hA i (hp i)) ⟨y, hyW, hA i hy, hmin i y hy⟩

/-- Limits of the best value of a utility over converging sets of curves. -/
theorem SetLim.tendsto_sSup (h : SetLim l A B) (hA : ∀ i, A i ⊆ curveSpace) (hB : B ⊆ curveSpace)
    (hc : ∀ i, IsCompact (A i)) (hne : ∀ i, (A i).Nonempty)
    {g : ι → C(ℝ≥0, ℝ) → ℝ} {g₀ : C(ℝ≥0, ℝ) → ℝ} {V M : ℝ} (hV : IsGreatest (g₀ '' B) V)
    (hM : ∀ i, ∀ p ∈ A i, g i p ≤ M)
    (hg : ∀ p ∈ B, ∀ (U : Ultrafilter ι), (U : Filter ι) ≤ l → ∀ q : ι → C(ℝ≥0, ℝ),
      (∀ᶠ i in (U : Filter ι), q i ∈ A i) → Tendsto q U (𝓝 p) →
      Tendsto (fun i => g i (q i)) U (𝓝 (g₀ p))) :
    Tendsto (fun i => sSup (g i '' A i)) l (𝓝 V) := by
  obtain ⟨⟨p₀, hp₀, rfl⟩, hub⟩ := hV
  have hbdd : ∀ i, BddAbove (g i '' A i) := fun i => ⟨M, by rintro _ ⟨p, hp, rfl⟩; exact hM i p hp⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · by_contra hn
    obtain ⟨U, hU, h1⟩ := exists_ultrafilter_of_not hn
    obtain ⟨p, hp, hlim⟩ := h.exists_seq hA hB hc hne hp₀
    have h2 := hg p₀ hp₀ U hU p (Eventually.of_forall hp) (hlim.mono_left hU)
    obtain ⟨i, hi, hi'⟩ := (h1.and (h2.eventually (lt_mem_nhds ha))).exists
    exact hi (hi'.trans_le (le_csSup (hbdd i) ⟨p i, hp i, rfl⟩))
  · by_contra hn
    obtain ⟨U, hU, h1⟩ := exists_ultrafilter_of_not hn
    obtain ⟨b, hb, hba⟩ := exists_between ha
    have h2 : ∀ᶠ i in (U : Filter ι), ∃ p, p ∈ A i ∧ b < g i p := h1.mono fun i hi => by
      obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ((hne i).image _)
        (hba.trans_le (not_lt.1 hi))
      exact ⟨p, hp, hlt⟩
    obtain ⟨p, hp⟩ := Filter.skolem.1 h2
    obtain ⟨q, hq, hlim⟩ := h.outer U hU p (hp.mono fun i hi => hi.1)
    have h3 := hg q hq U hU p (hp.mono fun i hi => hi.1) hlim
    have h4 : b ≤ g₀ q := ge_of_tendsto h3 (hp.mono fun i hi => hi.2.le)
    exact absurd (hub ⟨q, hq, rfl⟩) (not_le.2 (hb.trans_le h4))
end

end ConditionalDriftTestPower
