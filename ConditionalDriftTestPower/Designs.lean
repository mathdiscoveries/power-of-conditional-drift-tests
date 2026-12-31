/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FairRecord

/-!
# Example designs and regimes

Designs with one or two charged magnitudes, and sequences of designs with density `n / 2^m`
converging to `0`, to `1` and to `∞`. They show that the hypotheses of the main theorem can be met.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The law on `R` with mass `1 - q` at `a` and mass `q` at `b`. -/
noncomputable def pairLaw {R : Set ℝ} (q : ℝ) (a b : R) : Measure R :=
  ENNReal.ofReal (1 - q) • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b

theorem isProbabilityMeasure_pairLaw {R : Set ℝ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (a b : R) :
    IsProbabilityMeasure (pairLaw q a b) := by
  constructor
  simp only [pairLaw, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0, sub_add_cancel, ENNReal.ofReal_one]

theorem integrable_pairLaw {R : Set ℝ} (q : ℝ) (a b : R) (f : R → ℝ) :
    Integrable f (pairLaw q a b) :=
  ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

theorem integral_pairLaw {R : Set ℝ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (a b : R) (f : R → ℝ) :
    ∫ r, f r ∂pairLaw q a b = (1 - q) * f a + q * f b := by
  rw [pairLaw, integral_add_measure
    ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]

theorem secondMoment_pairLaw {R : Set ℝ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (a b : R) :
    secondMoment (pairLaw q a b) = (1 - q) * (a : ℝ) ^ 2 + q * (b : ℝ) ^ 2 :=
  integral_pairLaw h0 h1 a b _

/-- A design with allowed magnitudes `R` whose law charges at most two points of `R`. -/
noncomputable def pairDesign (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) (R : Set ℝ) (hR : MeasurableSet R)
    (hpos : ∀ r ∈ R, 0 < r) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (a b : R) : WordDesign where
  m := m
  n := n
  one_le_m := hm
  two_le_n := hn
  radii := R
  measurable_radii := hR
  radii_nonempty := ⟨a, a.2⟩
  radii_pos := hpos
  law := pairLaw q a b
  prob := isProbabilityMeasure_pairLaw hq.1 hq.2 a b
  finite_moment := integrable_pairLaw q a b _

theorem pairClock_pos {m n : ℕ} (hn : 2 ≤ n) : 0 < pairClock m n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [pairClock]
  exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)

theorem WordDesign.h_pos (d : WordDesign) : 0 < d.h := pairClock_pos d.two_le_n

/-- The second moment of the magnitude law of a design is positive. -/
theorem secondMoment_pos (d : WordDesign) : 0 < secondMoment d.law := by
  have := d.prob
  refine (integral_pos_iff_support_of_nonneg (fun r => sq_nonneg _) d.finite_moment).2 ?_
  have : (Function.support fun r : d.radii => (r : ℝ) ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun r => (pow_pos (d.radii_pos r r.2) 2).ne'
  rw [this, measure_univ]
  exact one_pos

/-! ### Record sizes with a given density -/

theorem two_le_pow₂ (N : ℕ) : 2 ≤ 2 ^ (N + 1) := by
  rw [pow_succ]; have := Nat.one_le_two_pow (n := N); omega

theorem two_le_pow₄ (N : ℕ) : 2 ≤ 4 ^ (N + 1) := by
  rw [pow_succ]; have := Nat.one_le_pow N 4 (by norm_num); omega

private theorem nat_div_two_pow (a k : ℕ) :
    ((a : ℕ) : ℝ≥0∞) / 2 ^ k = ENNReal.ofReal ((a : ℝ) / 2 ^ k) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num)]
  simp

private theorem tendsto_two_pow : Tendsto (fun N : ℕ => (2 : ℝ) ^ (N + 1)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)

private theorem tendsto_nat_pow {b : ℕ} (hb : 1 < b) :
    Tendsto (fun N : ℕ => b ^ (N + 1)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1)

private theorem tendsto_half : Tendsto (fun N : ℕ => ((2 : ℝ) ^ (N + 1) - 1) / 2) atTop atTop :=
  (tendsto_atTop_add_const_right _ (-1) tendsto_two_pow).atTop_div_const (by norm_num)

private theorem four_eq (N : ℕ) : (4 : ℝ) ^ (N + 1) = 2 ^ (N + 1) * 2 ^ (N + 1) := by
  rw [← mul_pow]; norm_num

private theorem eight_eq (N : ℕ) :
    (2 : ℝ) ^ (3 * (N + 1)) = 2 ^ (N + 1) * 2 ^ (N + 1) * 2 ^ (N + 1) := by ring

/-- Designs with `m = N + 1` and `n = 2^m` have density one. -/
theorem isRegime_one {d : ℕ → WordDesign} (hm : ∀ N, (d N).m = N + 1)
    (hn : ∀ N, (d N).n = 2 ^ (N + 1)) : IsRegime d 1 where
  words := by simpa only [hm] using tendsto_add_atTop_nat 1
  length := by simpa only [hn] using tendsto_nat_pow (by norm_num)
  clock := by
    refine tendsto_half.congr fun N => ?_
    have : (2 : ℝ) ^ (N + 1) ≠ 0 := by positivity
    rw [WordDesign.h, pairClock, hm, hn]
    push_cast
    field_simp
  density := by
    refine tendsto_const_nhds.congr fun N => ?_
    rw [hm, hn, nat_div_two_pow]
    push_cast
    rw [div_self (by positivity), ENNReal.ofReal_one]

/-- Designs with `m = 3 (N + 1)` and `n = 4^(N + 1)` have density tending to zero. -/
theorem isRegime_zero {d : ℕ → WordDesign} (hm : ∀ N, (d N).m = 3 * (N + 1))
    (hn : ∀ N, (d N).n = 4 ^ (N + 1)) : IsRegime d 0 where
  words := by
    simpa only [hm] using (tendsto_add_atTop_nat 1).const_mul_atTop' (by norm_num : 0 < 3)
  length := by simpa only [hn] using tendsto_nat_pow (by norm_num)
  clock := by
    refine tendsto_atTop_mono (fun N => ?_) tendsto_half
    have h1 : (1 : ℝ) ≤ 2 ^ (N + 1) := one_le_pow₀ (by norm_num)
    rw [WordDesign.h, pairClock, hm, hn]
    push_cast
    rw [four_eq, eight_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    generalize (2 : ℝ) ^ (N + 1) = x at h1
    have : 0 ≤ x * x * (x - 1) := by
      have := sub_nonneg.2 h1
      positivity
    nlinarith
  density := by
    have h : Tendsto (fun N : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (N + 1))) atTop
        (𝓝 (ENNReal.ofReal 0)) := (ENNReal.continuous_ofReal.tendsto 0).comp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun N => ?_
    rw [hm, hn, nat_div_two_pow]
    push_cast
    congr 1
    rw [four_eq, eight_eq, one_div_pow]
    field_simp

/-- Designs with `m = N + 1` and `n = 4^m` have density tending to infinity. -/
theorem isRegime_top {d : ℕ → WordDesign} (hm : ∀ N, (d N).m = N + 1)
    (hn : ∀ N, (d N).n = 4 ^ (N + 1)) : IsRegime d ⊤ where
  words := by simpa only [hm] using tendsto_add_atTop_nat 1
  length := by simpa only [hn] using tendsto_nat_pow (by norm_num)
  clock := by
    refine tendsto_atTop_mono (fun N => ?_) tendsto_half
    have h1 : (1 : ℝ) ≤ 2 ^ (N + 1) := one_le_pow₀ (by norm_num)
    rw [WordDesign.h, pairClock, hm, hn]
    push_cast
    rw [four_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    generalize (2 : ℝ) ^ (N + 1) = x at h1
    have h2 : 0 ≤ x - 1 := sub_nonneg.2 h1
    have : 0 ≤ x * (x - 1) * (x * x + x - 1) := by
      have : 0 ≤ x * x + x - 1 := by nlinarith
      positivity
    nlinarith
  density := by
    refine (ENNReal.tendsto_ofReal_atTop.comp tendsto_two_pow).congr fun N => ?_
    rw [Function.comp, hm, hn, nat_div_two_pow]
    push_cast
    congr 1
    rw [four_eq]
    field_simp

/-! ### The size of the largest allowed magnitude -/

theorem le_supRadius {R : Set ℝ} {r : ℝ} (h : r ∈ R) : ENNReal.ofReal r ≤ supRadius R :=
  le_iSup₂ (f := fun r _ => ENNReal.ofReal r) r h

theorem supRadius_le {R : Set ℝ} {C : ℝ} (h : ∀ r ∈ R, r ≤ C) :
    supRadius R ≤ ENNReal.ofReal C :=
  iSup₂_le fun r hr => ENNReal.ofReal_le_ofReal (h r hr)

/-- An unbounded set of magnitudes has supremum `∞`. -/
theorem supRadius_eq_top {R : Set ℝ} (h : ∀ C : ℝ, ∃ r ∈ R, C ≤ r) : supRadius R = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun C => ?_
  obtain ⟨r, hr, hC⟩ := h C
  refine le_trans ?_ (le_supRadius hr)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hC

/-- With allowed magnitudes at most `C` and second moments at least `v₀ > 0`, the radius ratio tends
to zero in every regime. -/
theorem tendsto_radiusRatio_zero {d : ℕ → WordDesign} {lam : ℝ≥0∞} (hd : IsRegime d lam) {C v₀ : ℝ}
    (hC : ∀ N, ∀ r ∈ (d N).radii, r ≤ C) (hv0 : 0 < v₀) (hv : ∀ N, v₀ ≤ secondMoment (d N).law) :
    Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N => min ((d N).n : ℝ) (d N).h) atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [(tendsto_natCast_atTop_atTop.comp hd.length).eventually_ge_atTop b,
        hd.clock.eventually_ge_atTop b] with N a1 a2
      exact le_min a1 a2
  have h2 : Tendsto (fun N => √(v₀ * min ((d N).n : ℝ) (d N).h)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (h1.const_mul_atTop hv0)
  have h3 : Tendsto (fun N => ENNReal.ofReal C /
      ENNReal.ofReal √(v₀ * min ((d N).n : ℝ) (d N).h)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_div (a := ENNReal.ofReal C)
      (ENNReal.tendsto_ofReal_atTop.comp h2) (Or.inr ENNReal.ofReal_ne_top)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
    fun N => ?_
  refine ENNReal.div_le_div (supRadius_le (hC N)) (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  exact mul_le_mul_of_nonneg_right (hv N) (le_min (Nat.cast_nonneg _) (d N).h_pos.le)

/-- With magnitude laws of second moment one and allowed magnitudes that reach `n`, the radius
ratio tends to infinity in every regime. -/
theorem tendsto_radiusRatio_top {d : ℕ → WordDesign} {lam : ℝ≥0∞} (hd : IsRegime d lam)
    (hn : ∀ N, ((d N).n : ℝ) ∈ (d N).radii) (hv : ∀ N, secondMoment (d N).law = 1) :
    Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 ⊤) := by
  have h2 : Tendsto (fun N => ENNReal.ofReal √((d N).n : ℝ)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hd.length))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun N => ?_)
    fun _ => le_top
  have h0 : 0 < ((d N).n : ℝ) := by
    have := (d N).two_le_n
    exact_mod_cast (by omega : 0 < (d N).n)
  have h3 : 0 < √((d N).n : ℝ) := Real.sqrt_pos.2 h0
  calc ENNReal.ofReal √((d N).n : ℝ) = ENNReal.ofReal ((d N).n : ℝ) /
        ENNReal.ofReal √((d N).n : ℝ) := by
        rw [← ENNReal.ofReal_div_of_pos h3, Real.div_sqrt]
    _ ≤ (d N).radiusRatio := by
        refine ENNReal.div_le_div (le_supRadius (hn N)) (ENNReal.ofReal_le_ofReal
          (Real.sqrt_le_sqrt ?_))
        rw [hv N, one_mul]
        exact min_le_left _ _

/-- Uniformly bounded normalized magnitudes have negligible tails. -/
theorem hasNegligibleTails_of_le {d : ℕ → WordDesign} {K₀ : ℝ}
    (h : ∀ N, ∀ r ∈ (d N).radii, r ^ 2 ≤ K₀ * secondMoment (d N).law) :
    HasNegligibleTails d := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop K₀] with K hK
  have h1 : ∀ N, tailMoment (d N).law K = 0 := fun N => by
    have h2 : {r : (d N).radii | K * secondMoment (d N).law < (r : ℝ) ^ 2} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun r hr => ?_
      have h3 : 0 ≤ secondMoment (d N).law := integral_nonneg fun r => sq_nonneg _
      exact absurd (hr.trans_le ((h N r r.2).trans (mul_le_mul_of_nonneg_right hK h3)))
        (lt_irrefl _)
    rw [tailMoment, h2, Measure.restrict_empty, lintegral_zero_measure]
  simp only [h1]
  exact (limsup_const (0 : ℝ≥0∞)).symm

/-! ### Magnitude laws with escaping mass -/

theorem escaping_mem (N : ℕ) : 0 ≤ 1 / ((N : ℝ) + 2) ^ 2 ∧ 1 / ((N : ℝ) + 2) ^ 2 ≤ 1 := by
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- With mass `1 / k²` at `k = N + 2` and the other mass at one, the tail moment at each `K` with
`2 |K| ≤ N` is at least one half. -/
theorem escaping_tail (N : ℕ) (K : ℝ) (hK : 2 * |K| ≤ N) :
    ENNReal.ofReal (1 / 2) ≤ tailMoment (pairLaw (R := Set.Ioi 0) (1 / ((N : ℝ) + 2) ^ 2)
      ⟨1, Set.mem_Ioi.2 one_pos⟩ ⟨(N : ℝ) + 2, Set.mem_Ioi.2 (by positivity)⟩) K := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk : (0 : ℝ) < ((N : ℝ) + 2) ^ 2 := by positivity
  obtain ⟨q0, q1⟩ := escaping_mem N
  have hv := secondMoment_pairLaw (R := Set.Ioi 0) q0 q1 ⟨1, Set.mem_Ioi.2 one_pos⟩
    ⟨(N : ℝ) + 2, Set.mem_Ioi.2 (by positivity)⟩
  have hv' : secondMoment (pairLaw (R := Set.Ioi 0) (1 / ((N : ℝ) + 2) ^ 2)
      ⟨1, Set.mem_Ioi.2 one_pos⟩ ⟨(N : ℝ) + 2, Set.mem_Ioi.2 (by positivity)⟩) =
      2 - 1 / ((N : ℝ) + 2) ^ 2 := by
    rw [hv]
    show (1 - 1 / ((N : ℝ) + 2) ^ 2) * 1 ^ 2 + 1 / ((N : ℝ) + 2) ^ 2 * ((N : ℝ) + 2) ^ 2 = _
    field_simp
    ring
  have hlo : 1 ≤ 2 - 1 / ((N : ℝ) + 2) ^ 2 := by linarith
  have hhi : 2 - 1 / ((N : ℝ) + 2) ^ 2 ≤ 2 := by linarith
  rw [tailMoment, hv']
  generalize 2 - 1 / ((N : ℝ) + 2) ^ 2 = v at hlo hhi
  have hmem : (⟨(N : ℝ) + 2, Set.mem_Ioi.2 (by positivity)⟩ : Set.Ioi (0 : ℝ)) ∈
      {r : Set.Ioi (0 : ℝ) | K * v < (r : ℝ) ^ 2} := by
    show K * v < ((N : ℝ) + 2) ^ 2
    have h1 : K * v ≤ |K| * 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)).trans
        (mul_le_mul_of_nonneg_left hhi (abs_nonneg K))
    nlinarith
  have hms : MeasurableSet {r : Set.Ioi (0 : ℝ) | K * v < (r : ℝ) ^ 2} :=
    measurableSet_lt measurable_const (measurable_subtype_coe.pow_const 2)
  rw [← lintegral_indicator hms, pairLaw, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, Set.indicator_of_mem hmem]
  refine le_trans ?_ le_add_self
  rw [smul_eq_mul, ← ENNReal.ofReal_mul q0]
  refine ENNReal.ofReal_le_ofReal ?_
  show 1 / 2 ≤ 1 / ((N : ℝ) + 2) ^ 2 * (((N : ℝ) + 2) ^ 2 / v)
  rw [one_div_mul_eq_div, div_div_cancel_left' hk.ne', ← one_div]
  exact one_div_le_one_div_of_le (by linarith) hhi

/-! ### Two families of designs -/

/-- The design with allowed magnitudes `{1, 2}`, each charged with probability one half. -/
noncomputable def twoPoint (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) : WordDesign :=
  pairDesign m n hm hn {1, 2} (Set.toFinite _).measurableSet
    (by rintro r (rfl | rfl) <;> norm_num) (1 / 2) (by norm_num) ⟨1, by simp⟩ ⟨2, by simp⟩

/-- The design whose allowed magnitudes are the set `R`, with law concentrated at `1 ∈ R`. -/
noncomputable def unitDesign (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) (R : Set ℝ)
    (hR : MeasurableSet R) (hpos : ∀ r ∈ R, 0 < r) (h1 : (1 : ℝ) ∈ R) : WordDesign :=
  pairDesign m n hm hn R hR hpos 0 (by norm_num) ⟨1, h1⟩ ⟨1, h1⟩

theorem secondMoment_twoPoint (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    secondMoment (twoPoint m n hm hn).law = 5 / 2 := by
  refine (secondMoment_pairLaw (by norm_num) (by norm_num) _ _).trans ?_
  norm_num

theorem rho_twoPoint (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    rho (twoPoint m n hm hn).law = 3 / 2 / √(5 / 2) := by
  rw [rho, secondMoment_twoPoint]
  congr 1
  refine (integral_pairLaw (by norm_num) (by norm_num) _ _ _).trans ?_
  norm_num

theorem rho_twoPoint_mem : 0 < 3 / 2 / √(5 / 2 : ℝ) ∧ 3 / 2 / √(5 / 2 : ℝ) < 1 := by
  have h : 0 < √(5 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  exact ⟨by positivity, (div_lt_one h).2 (Real.lt_sqrt_of_sq_lt (by norm_num))⟩

theorem secondMoment_unitDesign (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) (R : Set ℝ)
    (hR : MeasurableSet R) (hpos : ∀ r ∈ R, 0 < r) (h1 : (1 : ℝ) ∈ R) :
    secondMoment (unitDesign m n hm hn R hR hpos h1).law = 1 := by
  refine (secondMoment_pairLaw (by norm_num) (by norm_num) _ _).trans ?_
  norm_num

end ConditionalDriftTestPower
