/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Main

/-!
# Tests of the definitions and witnesses for the hypotheses

1. For each definition, a test that holds and a test that fails.
2. For each compared theorem with hypotheses, a witness that satisfies all of them together. For the
   main theorem there are also witnesses for the hypotheses inside each of its parts (A), (B), (C).
-/

@[expose] public section

namespace ConditionalDriftTestPower.Sanity

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section Curves

/-! ## Tests: curves -/

theorem curveSpace_holds : ContinuousMap.const ℝ≥0 (1 / 2 : ℝ) ∈ curveSpace :=
  fun _ => ⟨by simp, by simp; norm_num⟩

theorem curveSpace_fails : ¬ ContinuousMap.const ℝ≥0 (2 : ℝ) ∈ curveSpace := fun h => by
  have := (h 0).2
  norm_num at this

/-- The weights `2^{-l}`, `l ≥ 1`, sum to one, so constant curves are at the distance of their
values. -/
theorem curveDist_const (a b : ℝ) :
    curveDist (ContinuousMap.const ℝ≥0 a) (ContinuousMap.const ℝ≥0 b) = |a - b| := by
  have h : ∀ l : ℕ, Nonempty (Set.Icc (0 : ℝ≥0) ((l : ℝ≥0) + 1)) := fun l => ⟨⟨0, by simp⟩⟩
  simp only [curveDist, ContinuousMap.const_apply, ciSup_const]
  rw [tsum_mul_right]
  have h2 : ∑' l : ℕ, (1 / 2 : ℝ) ^ (l + 1) = 1 := by
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_two]
    norm_num
  rw [h2, one_mul]

theorem curveDist_fails :
    curveDist (ContinuousMap.const ℝ≥0 1) (ContinuousMap.const ℝ≥0 0) ≠ 0 := by
  rw [curveDist_const]; norm_num

theorem curveHausdorff_holds (A : Set C(ℝ≥0, ℝ)) : curveHausdorff A A = 0 := by
  refine le_antisymm (iInf₂_le_of_le 0 ?_ le_rfl) bot_le
  have h : ∀ p : C(ℝ≥0, ℝ), curveDist p p ≤ ((0 : ℝ≥0) : ℝ) := fun p => by simp [curveDist]
  exact ⟨fun p hp => ⟨p, hp, h p⟩, fun p hp => ⟨p, hp, h p⟩⟩

theorem curveHausdorff_fails :
    curveHausdorff {ContinuousMap.const ℝ≥0 1} {ContinuousMap.const ℝ≥0 0} ≠ 0 := by
  have : (1 : ℝ≥0∞) ≤ curveHausdorff {ContinuousMap.const ℝ≥0 1} {ContinuousMap.const ℝ≥0 0} := by
    refine le_iInf₂ fun r hr => ?_
    obtain ⟨q, hq, h⟩ := hr.1 _ rfl
    rw [Set.mem_singleton_iff.1 hq, curveDist_const] at h
    have h' : (1 : ℝ) ≤ r := by simpa using h
    exact_mod_cast h'
  exact (zero_lt_one.trans_le this).ne'

/-- The distance from a set with one curve to the empty set is infinite. -/
theorem curveHausdorff_empty (p : C(ℝ≥0, ℝ)) : curveHausdorff {p} ∅ = ⊤ := by
  refine iInf₂_eq_top.2 fun r hr => ?_
  obtain ⟨q, hq, -⟩ := hr.1 p rfl
  exact absurd hq (Set.notMem_empty q)

/-- On curves with values in `[0, 1]`, convergence in the compact-open topology is convergence in
the metric `curveDist`. -/
theorem curveDist_tendsto_iff {p : ℕ → C(ℝ≥0, ℝ)} {q : C(ℝ≥0, ℝ)} (hp : ∀ i, p i ∈ curveSpace)
    (hq : q ∈ curveSpace) :
    Tendsto p atTop (𝓝 q) ↔ Tendsto (fun i => curveDist (p i) q) atTop (𝓝 0) :=
  tendsto_iff_curveDist hp hq

end Curves

section Records

/-! ## Tests: designs -/

/-- Every set of sizes `m ≥ 1`, `n ≥ 2` and every nonempty Borel set of positive magnitudes occurs,
unbounded sets included. -/
theorem wordDesign_holds (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) {R : Set ℝ} (hR : MeasurableSet R)
    (hpos : ∀ r ∈ R, 0 < r) (hne : R.Nonempty) :
    ∃ d : WordDesign, d.m = m ∧ d.n = n ∧ d.radii = R := by
  obtain ⟨r, hr⟩ := hne
  exact ⟨pairDesign m n hm hn R hR hpos 0 (by norm_num) ⟨r, hr⟩ ⟨r, hr⟩, rfl, rfl, rfl⟩

/-- Zero is never an allowed magnitude. -/
theorem wordDesign_fails : ¬ ∃ d : WordDesign, (0 : ℝ) ∈ d.radii :=
  fun ⟨d, h⟩ => lt_irrefl _ (d.radii_pos 0 h)

/-- The law of a design need not charge every allowed magnitude. -/
theorem wordDesign_uncharged : ∃ d : WordDesign, ∃ r : d.radii, d.law {r} = 0 := by
  refine ⟨unitDesign 1 2 le_rfl le_rfl {1, 2} (Set.toFinite _).measurableSet
    (by rintro r (rfl | rfl) <;> norm_num) (by simp), ⟨2, by simp [unitDesign, pairDesign]⟩, ?_⟩
  have h12 : (⟨1, by simp⟩ : ({1, 2} : Set ℝ)) ≠ ⟨2, by simp⟩ := fun h => by
    have := congrArg Subtype.val h
    norm_num at this
  show pairLaw 0 (⟨1, by simp⟩ : ({1, 2} : Set ℝ)) ⟨1, by simp⟩ {⟨2, by simp⟩} = 0
  rw [pairLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Set.indicator_of_notMem (fun h => h12 (Set.mem_singleton_iff.1 h))]
  simp

theorem secondMoment_holds (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    secondMoment (twoPoint m n hm hn).law = 5 / 2 := secondMoment_twoPoint m n hm hn

/-- The second moment of a design is positive. -/
theorem secondMoment_fails (d : WordDesign) : secondMoment d.law ≠ 0 := (secondMoment_pos d).ne'

/-- A point law has ratio one, and the uniform law on `{1, 2}` has a ratio in `(0, 1)`. -/
theorem rho_holds :
    rho (unitDesign 1 2 le_rfl le_rfl (Set.Ioi 0) measurableSet_Ioi (fun _ h => Set.mem_Ioi.1 h)
      (Set.mem_Ioi.2 one_pos)).law = 1 ∧
      0 < rho (twoPoint 1 2 le_rfl le_rfl).law ∧ rho (twoPoint 1 2 le_rfl le_rfl).law < 1 := by
  refine ⟨?_, ?_⟩
  · rw [rho, secondMoment_unitDesign, Real.sqrt_one, div_one]
    refine (integral_pairLaw (by norm_num) (by norm_num) _ _ _).trans ?_
    norm_num
  · rw [rho_twoPoint]; exact rho_twoPoint_mem

theorem rho_fails : rho (twoPoint 1 2 le_rfl le_rfl).law ≠ 1 := rho_holds.2.2.ne

theorem supRadius_holds : supRadius {1, 2} = 2 ∧ supRadius (Set.Ioi 0) = ⊤ := by
  constructor
  · refine le_antisymm ?_ ?_
    · refine (supRadius_le (C := 2) ?_).trans (by simp)
      rintro r (rfl | rfl) <;> norm_num
    · refine le_trans (by simp) (le_supRadius (R := {1, 2}) (r := 2) (by simp))
  · exact supRadius_eq_top fun C => ⟨max C 1, lt_max_of_lt_right one_pos, le_max_left _ _⟩

theorem supRadius_fails : supRadius {1, 2} ≠ ⊤ := by rw [supRadius_holds.1]; simp

theorem pairClock_holds : pairClock 1 2 = 1 / 2 := by rw [pairClock]; norm_num

theorem pairClock_fails : pairClock 1 2 ≠ 1 := by rw [pairClock]; norm_num

theorem h_holds : WordDesign.h (twoPoint 1 2 le_rfl le_rfl) = 1 / 2 := pairClock_holds

theorem h_fails (d : WordDesign) : d.h ≠ 0 := d.h_pos.ne'

/-- The ratio is infinite exactly when the allowed magnitudes are unbounded. -/
theorem radiusRatio_holds (d : WordDesign) : d.radiusRatio = ⊤ ↔ supRadius d.radii = ⊤ := by
  have h0 : 0 < secondMoment d.law * min (d.n : ℝ) d.h :=
    mul_pos (secondMoment_pos d) (lt_min (by exact_mod_cast (by have := d.two_le_n; omega : 0 < d.n))
      d.h_pos)
  rw [WordDesign.radiusRatio, ENNReal.div_eq_top]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 h0)).ne'
    · exact h
  · exact fun h => Or.inr ⟨h, ENNReal.ofReal_ne_top⟩

/-- For the magnitudes `{1, 2}` with equal weights, `m = 1` and `n = 2` the ratio is
`2 / √(5 / 4)`, which is not one. -/
theorem radiusRatio_fails : WordDesign.radiusRatio (twoPoint 1 2 le_rfl le_rfl) ≠ 1 := by
  have e : min (((twoPoint 1 2 le_rfl le_rfl).n : ℕ) : ℝ) (twoPoint 1 2 le_rfl le_rfl).h = 1 / 2 := by
    rw [h_holds]
    show min ((2 : ℕ) : ℝ) (1 / 2) = 1 / 2
    norm_num
  have e2 : supRadius (twoPoint 1 2 le_rfl le_rfl).radii = 2 := supRadius_holds.1
  rw [WordDesign.radiusRatio, e, e2, secondMoment_twoPoint]
  intro h
  have h1 : (2 : ℝ≥0∞) = ENNReal.ofReal √(5 / 2 * (1 / 2)) := by
    have hp : ENNReal.ofReal √(5 / 2 * (1 / 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by norm_num))).ne'
    exact (ENNReal.div_eq_one_iff hp ENNReal.ofReal_ne_top).1 h
  have h2 : √(5 / 2 * (1 / 2) : ℝ) < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : ENNReal.ofReal √(5 / 2 * (1 / 2)) < ENNReal.ofReal 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 h2
  rw [← h1] at h3
  simp at h3

/-- Every normalized squared magnitude of the point law at one equals one. The tail moment is zero
at `K = 1` and one at `K = 1 / 2`. -/
theorem tailMoment_holds :
    tailMoment (unitDesign 1 2 le_rfl le_rfl {1} (measurableSet_singleton _)
      (by rintro r rfl; exact one_pos) (Set.mem_singleton 1)).law 1 = 0 ∧
    tailMoment (unitDesign 1 2 le_rfl le_rfl {1} (measurableSet_singleton _)
      (by rintro r rfl; exact one_pos) (Set.mem_singleton 1)).law (1 / 2) = 1 := by
  have hr : ∀ r : ({1} : Set ℝ), (r : ℝ) = 1 := fun r => r.2
  constructor
  · rw [tailMoment, secondMoment_unitDesign]
    have : {r : ({1} : Set ℝ) | (1 : ℝ) * 1 < (r : ℝ) ^ 2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun r (h : (1 : ℝ) * 1 < (r : ℝ) ^ 2) => by
        rw [hr r] at h; norm_num at h
    show ∫⁻ r in {r : ({1} : Set ℝ) | (1 : ℝ) * 1 < (r : ℝ) ^ 2},
      ENNReal.ofReal ((r : ℝ) ^ 2 / 1) ∂pairLaw 0 (⟨1, rfl⟩ : ({1} : Set ℝ)) ⟨1, rfl⟩ = 0
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  · rw [tailMoment, secondMoment_unitDesign]
    have h1 : {r : ({1} : Set ℝ) | (1 / 2 : ℝ) * 1 < (r : ℝ) ^ 2} = Set.univ :=
      Set.eq_univ_of_forall fun r => by
        show (1 / 2 : ℝ) * 1 < (r : ℝ) ^ 2
        rw [hr r]; norm_num
    have hp : IsProbabilityMeasure (pairLaw 0 (⟨1, rfl⟩ : ({1} : Set ℝ)) ⟨1, rfl⟩) :=
      isProbabilityMeasure_pairLaw le_rfl zero_le_one _ _
    show ∫⁻ r in {r : ({1} : Set ℝ) | (1 / 2 : ℝ) * 1 < (r : ℝ) ^ 2},
      ENNReal.ofReal ((r : ℝ) ^ 2 / 1) ∂pairLaw 0 (⟨1, rfl⟩ : ({1} : Set ℝ)) ⟨1, rfl⟩ = 1
    rw [h1, Measure.restrict_univ]
    have h2 : ∀ r : ({1} : Set ℝ), ENNReal.ofReal ((r : ℝ) ^ 2 / 1) = 1 := fun r => by
      rw [hr r]; norm_num
    simp only [h2, lintegral_const, measure_univ, mul_one]

theorem tailMoment_fails :
    tailMoment (unitDesign 1 2 le_rfl le_rfl {1} (measurableSet_singleton _)
      (by rintro r rfl; exact one_pos) (Set.mem_singleton 1)).law (1 / 2) ≠ 0 := by
  rw [tailMoment_holds.2]; exact one_ne_zero

/-! ## Tests: the record and its null laws -/

variable {R : Set ℝ} {m n : ℕ}

/-- A record has `m` free initial signs, then `n` pairs. -/
theorem record_holds (a : Fin m → ℤˣ) (b : Fin n → ℤˣ × R) :
    ∃ ω : Record R m n, ω.1 = a ∧ ω.2 = b := ⟨(a, b), rfl, rfl⟩

theorem record_fails : ¬ ∃ ω : Record R m n, ∃ t, ((ω.2 t).2 : ℝ) ∉ R :=
  fun ⟨ω, t, h⟩ => h (ω.2 t).2.2

theorem signValue_holds (r : R) (a : Fin 1 → ℤˣ) :
    signValue (0 : Fin 1) ((a, fun _ => (-1, r)) : Record R 1 1) = -1 := by simp [signValue]

theorem signValue_fails (t : Fin n) (ω : Record R m n) : signValue t ω ≠ 0 := fun h => by
  have := abs_signValue t ω
  rw [h, abs_zero] at this
  exact zero_ne_one this

theorem priceChange_holds (r : R) (a : Fin 1 → ℤˣ) :
    priceChange (0 : Fin 1) ((a, fun _ => (-1, r)) : Record R 1 1) = -(r : ℝ) := by
  simp [priceChange, signValue]

theorem priceChange_fails (hpos : ∀ r ∈ R, 0 < r) (r : R) (a : Fin 1 → ℤˣ) :
    priceChange (0 : Fin 1) ((a, fun _ => (-1, r)) : Record R 1 1) ≠ (r : ℝ) := by
  rw [priceChange_holds]; linarith [hpos r r.2]

theorem driftCap_holds : 1 ≤ driftCap 1 1 2 := by
  rw [driftCap_one_two, one_le_div (by positivity)]
  exact Real.sqrt_le_one.2 (by norm_num)

theorem driftCap_lt : driftCap (1 / 2) 1 2 < 1 := by
  rw [driftCap_one_two, div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

theorem driftCap_fails : driftCap (1 / 2) 1 2 ≠ 1 := driftCap_lt.ne

/-- The past does not see the present pair. -/
theorem history_holds (t : Fin n) (ω : Record R m n) (c : ℤˣ × R) :
    history t (ω.1, Function.update ω.2 t c) = history t ω := by
  refine Prod.ext rfl (funext fun s => ?_)
  exact Function.update_of_ne s.2.ne _ _

/-- The past sees the initial signs. -/
theorem history_fails (t : Fin n) (ω : Record R 1 n) :
    history t ((fun k => -ω.1 k), ω.2) ≠ history t ω := by
  intro h
  exact absurd (congrFun (congrArg Prod.fst h) 0) (by simp [history])

theorem pastSigma_holds (t : Fin n) (k : Fin m) (s : ℤˣ) :
    MeasurableSet[pastSigma t] {ω : Record R m n | ω.1 k = s} := by
  have h : Measurable fun x : (Fin m → ℤˣ) × ({s : Fin n // s < t} → ℤˣ × R) => x.1 k :=
    (measurable_pi_apply k).comp measurable_fst
  exact ⟨{x | x.1 k = s}, h (measurableSet_singleton s), rfl⟩

/-- The sign of the present pair is not an event of the past. -/
theorem pastSigma_fails (r : R) :
    ¬ MeasurableSet[pastSigma (0 : Fin 1)] {ω : Record R m 1 | (ω.2 0).1 = 1} := by
  rintro ⟨A, -, hA⟩
  have h1 : (((fun _ => 1), fun _ => (1, r)) : Record R m 1) ∈ history (0 : Fin 1) ⁻¹' A := by
    rw [hA]; rfl
  have h2 : (((fun _ => 1), fun _ => (-1, r)) : Record R m 1) ∈ history (0 : Fin 1) ⁻¹' A := by
    have e : history (0 : Fin 1) (((fun _ => 1), fun _ => (-1, r)) : Record R m 1) =
        history (0 : Fin 1) (((fun _ => 1), fun _ => (1, r)) : Record R m 1) :=
      Prod.ext rfl (funext fun s => absurd s.2 (by simp))
    rw [Set.mem_preimage, e]; exact h1
  rw [hA] at h2
  exact absurd (show (-1 : ℤˣ) = 1 from h2) (by decide)

/-- For `m = 1`, `n = 2` and `ζ = 1` the drift cap is `√2`, so every point mass is a null law. -/
theorem isNullLaw_holds (ω : Record R 1 2) : IsNullLaw 1 (Measure.dirac ω) :=
  (isNullLaw_dirac_iff 1 ω).2 fun _ => le_mul_of_one_le_left (abs_nonneg _) driftCap_holds

/-- For `ζ = 1/2` the drift cap is below one, so no point mass is a null law. -/
theorem isNullLaw_fails (hpos : ∀ r ∈ R, 0 < r) (ω : Record R 1 2) :
    ¬ IsNullLaw (1 / 2) (Measure.dirac ω) := fun h => by
  have h1 := (isNullLaw_dirac_iff _ ω).1 h 0
  have h2 : 0 < |priceChange 0 ω| := abs_pos.2 (priceChange_ne_zero hpos 0 ω)
  nlinarith [driftCap_lt]

/-- For `ζ ≥ 0` the martingale laws are the null laws with conditional means zero. -/
theorem isMartingaleLaw_iff_null {ζ : ℝ} (hζ : 0 ≤ ζ) (Q : Measure (Record R m n)) :
    IsMartingaleLaw Q ↔
      IsNullLaw ζ Q ∧ ∀ t : Fin n, Q[priceChange t | pastSigma t] =ᵐ[Q] 0 :=
  isMartingaleLaw_iff hζ Q

/-- For every design the law with independent fair signs is a martingale law. -/
theorem isMartingaleLaw_holds (d : WordDesign) :
    IsMartingaleLaw (alternativeLaw d.m d.n d.law 0) := by
  have := d.prob
  exact isMartingaleLaw_fair d.law d.finite_moment

/-- A point mass moves the price surely, so it is no martingale law. -/
theorem isMartingaleLaw_fails (hpos : ∀ r ∈ R, 0 < r) (ω : Record R m 1) :
    ¬ IsMartingaleLaw (Measure.dirac ω) := fun h => by
  have h1 := (h.2 0).2
  rw [EventuallyEq, ae_dirac_eq, eventually_pure, condExp_dirac] at h1
  exact priceChange_ne_zero hpos 0 ω h1

theorem isTest_holds : IsTest fun _ : Record R m n => (1 / 2 : ℝ) :=
  ⟨measurable_const, fun _ => by norm_num⟩

theorem isTest_fails (r : R) : ¬ IsTest fun _ : Record R m n => (2 : ℝ) := fun h => by
  have := (h.2 (fun _ => 1, fun _ => (1, r))).2
  norm_num at this

theorem isLevelTest_holds {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ζ : ℝ) :
    IsLevelTest α ζ fun _ : Record R m n => α := by
  refine ⟨⟨measurable_const, fun _ => ⟨h0, h1⟩⟩, fun Q hQ => ?_⟩
  have := hQ.1
  simp

theorem isLevelTest_fails {α : ℝ} (h1 : α < 1) (r : R) :
    ¬ IsLevelTest α 1 fun _ : Record R 1 2 => (1 : ℝ) := fun h => by
  have := h.2 _ (isNullLaw_holds (fun _ => 1, fun _ => (1, r)))
  simp at this
  linarith

/-! ## Tests: the alternative laws -/

/-- `signLaw θ` is a probability measure with mean `θ`. -/
theorem signLaw_holds {θ : ℝ} (h : θ ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (signLaw θ) ∧ ∫ s : ℤˣ, ((s : ℤ) : ℝ) ∂signLaw θ = θ :=
  ⟨isProbabilityMeasure_signLaw h, integral_signLaw h⟩

theorem signLaw_fails : signLaw 1 ≠ signLaw 0 := fun h => by
  have h1 := integral_signLaw (θ := 1) (by norm_num)
  rw [h, integral_signLaw (by norm_num)] at h1
  norm_num at h1

theorem shiftWord_holds (a b c : ℤˣ) : shiftWord ![a, b] c = ![b, c] := by
  ext k; fin_cases k <;> rfl

theorem shiftWord_fails : shiftWord ![1, 1] (-1) ≠ ![-1, 1] := by
  rw [shiftWord_holds]; decide

/-- In the generated record, the word used at each time is the current word of the record. -/
theorem signWord_holds (z : Ingredients R m n) (t : Fin n) :
    signWord z.1 z.2.1 z.2.2.1 t.1 = recordWord (buildRecord z) t := signWord_eq_recordWord z t

/-- With all hidden signs and noises equal to `1`, one initial sign `-1` is forgotten after one
step. -/
theorem signWord_fails :
    signWord (m := 1) (n := 1) (fun _ => -1) (fun _ => 1) (fun _ => 1) 1 ≠ fun _ => -1 := by
  decide

/-- The ingredients can be chosen freely. -/
theorem ingredients_holds (a : Fin m → ℤˣ) (H : (Fin m → ℤˣ) → ℤˣ) (E : Fin n → ℤˣ)
    (M : Fin n → R) : ∃ z : Ingredients R m n, z = (a, H, E, M) := ⟨_, rfl⟩

theorem ingredients_fails : ¬ ∃ z : Ingredients R m n, ∃ t, (z.2.2.2 t : ℝ) ∉ R :=
  fun ⟨z, t, h⟩ => h (z.2.2.2 t).2

theorem ingredientLaw_holds {θ : ℝ} (h : θ ∈ Set.Icc (-1 : ℝ) 1) (d : WordDesign) :
    IsProbabilityMeasure (ingredientLaw m n θ d.law) := by
  have := d.prob
  exact isProbabilityMeasure_ingredientLaw h d.law

theorem ingredientLaw_fails {θ : ℝ} (h : θ ∈ Set.Icc (-1 : ℝ) 1) (d : WordDesign) :
    ingredientLaw m n θ d.law ≠ 0 := by
  have := ingredientLaw_holds (m := m) (n := n) h d
  exact IsProbabilityMeasure.ne_zero _

/-- The generated signs satisfy `S_t = H_{W_t} E_t`, and the initial signs and magnitudes are
kept. -/
theorem buildRecord_holds (z : Ingredients R m n) (t : Fin n) :
    (buildRecord z).1 = z.1 ∧ ((buildRecord z).2 t).2 = z.2.2.2 t ∧
      ((buildRecord z).2 t).1 = z.2.1 (signWord z.1 z.2.1 z.2.2.1 t) * z.2.2.1 t :=
  ⟨rfl, rfl, rfl⟩

theorem buildRecord_fails (a : Fin m → ℤˣ) (M : Fin 1 → R) :
    ((buildRecord ((a, fun _ => -1, fun _ => 1, M) : Ingredients R m 1)).2 0).1 ≠ 1 := by
  show (-1 : ℤˣ) * 1 ≠ 1
  decide

/-- The noise mean is `(τ / √h)^{1/2}` up to `√h`, and it is one from there on. -/
theorem noiseMean_holds (d : WordDesign) (τ : ℝ≥0) :
    ((τ : ℝ) ≤ √d.h → noiseMean d.m d.n τ = √(τ / √d.h)) ∧
      (√d.h ≤ τ → noiseMean d.m d.n τ = 1) := by
  have h0 : 0 < √(pairClock d.m d.n) := Real.sqrt_pos.2 d.h_pos
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [noiseMean, min_eq_left (show (τ : ℝ) ≤ √(pairClock d.m d.n) from h)]
    rfl
  · rw [noiseMean, min_eq_right (show √(pairClock d.m d.n) ≤ (τ : ℝ) from h), div_self h0.ne',
      Real.sqrt_one]

theorem noiseMean_fails : noiseMean 1 2 0 ≠ 1 := by rw [noiseMean_zero]; norm_num

/-- The alternative laws are probability laws that stay constant in the strength beyond `√h`. -/
theorem alternativeLaw_holds (d : WordDesign) {τ : ℝ≥0} (h : √d.h ≤ τ) :
    IsProbabilityMeasure (alternativeLaw d.m d.n d.law τ) ∧
      alternativeLaw d.m d.n d.law τ =
        alternativeLaw d.m d.n d.law ⟨√d.h, Real.sqrt_nonneg _⟩ := by
  have := d.prob
  refine ⟨isProbabilityMeasure_alternativeLaw d.law τ, ?_⟩
  unfold alternativeLaw
  rw [(noiseMean_holds d τ).2 h, (noiseMean_holds d ⟨√d.h, Real.sqrt_nonneg _⟩).2 le_rfl]

private theorem word_step (s₀ : Fin 1 → ℤˣ) (H : (Fin 1 → ℤˣ) → ℤˣ) (E : Fin 2 → ℤˣ)
    (h0 : s₀ 0 = 1) (h1 : H (signWord s₀ H E 0) * E 0 = 1) (hE : E = fun _ => 1) :
    H (signWord s₀ H E 1) * E 1 = 1 := by
  have e : ∀ w : Fin 1 → ℤˣ, w 0 = 1 → w = fun _ => 1 := fun w hw =>
    funext fun k => by rw [Subsingleton.elim k 0, hw]
  have e0 : signWord s₀ H E 0 = fun _ => 1 := e _ h0
  have e1 : signWord s₀ H E 1 = fun _ => 1 := by
    refine e _ ?_
    show (if h : 0 < 2 then shiftWord (signWord s₀ H E 0) (H (signWord s₀ H E 0) * E ⟨0, h⟩)
      else signWord s₀ H E 0) 0 = 1
    rw [dite_eq_left (by norm_num : 0 < 2)]
    exact h1
  rw [e0, hE] at h1
  rw [e1, hE]
  exact h1

/-- With full strength, `m = 1` and `n = 2`, a word that comes back is followed by the same sign, so
the conditional sign mean at the second time is not zero. -/
theorem signDrift_fails (ν : Measure R) [IsProbabilityMeasure ν] {τ : ℝ≥0}
    (hτ : √(pairClock 1 2) ≤ τ) :
    ¬ signDrift (m := 1) (n := 2) ν τ 1 =ᵐ[alternativeLaw 1 2 ν τ] 0 := by
  intro h
  have hθ : noiseMean 1 2 τ = 1 := by
    rw [noiseMean, min_eq_right hτ, div_self (Real.sqrt_pos.2 (pairClock_pos le_rfl)).ne',
      Real.sqrt_one]
  have p0 := isProbabilityMeasure_signLaw (θ := 0) (by norm_num)
  have p1 := isProbabilityMeasure_signLaw (θ := 1) (by norm_num)
  have hP := isProbabilityMeasure_alternativeLaw (m := 1) (n := 2) ν τ
  let B : Set ((Fin 1 → ℤˣ) × ({s : Fin 2 // s < 1} → ℤˣ × R)) :=
    {x | x.1 0 = 1 ∧ (x.2 ⟨0, by decide⟩).1 = 1}
  have hB : MeasurableSet B :=
    (((measurable_pi_apply 0).comp measurable_fst) (measurableSet_singleton 1)).inter
      ((measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd))
        (measurableSet_singleton 1))
  let A : Set (Record R 1 2) := history 1 ⁻¹' B
  have hA : MeasurableSet[pastSigma 1] A := ⟨B, hB, rfl⟩
  have hA' : MeasurableSet A := pastSigma_le 1 _ hA
  -- all noises are one
  have hE : ∀ᵐ z ∂ingredientLaw 1 2 1 ν, z.2.2.1 = fun _ => 1 := by
    have hs : ∀ᵐ s ∂signLaw 1, s = 1 := by
      rw [ae_iff, signLaw]
      simp
    have h2 : ∀ t : Fin 2, ∀ᵐ z ∂ingredientLaw 1 2 1 ν, z.2.2.1 t = 1 := fun t => by
      have hmp : MeasurePreserving (fun z : Ingredients R 1 2 => z.2.2.1 t)
          (ingredientLaw 1 2 1 ν) (signLaw 1) :=
        (measurePreserving_eval (fun _ : Fin 2 => signLaw 1) t).comp
          (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd))
      exact hmp.quasiMeasurePreserving.ae hs
    filter_upwards [ae_all_iff.2 h2] with z hz
    exact funext hz
  have hsign : ∀ᵐ ω ∂alternativeLaw 1 2 ν τ, ω ∈ A → signValue 1 ω = 1 := by
    rw [alternativeLaw, hθ]
    refine (ae_map_iff measurable_buildRecord.aemeasurable ?_).2 ?_
    · exact (hA'.compl).union (measurable_signValue 1 (measurableSet_singleton 1)) |>.congr
        (by ext ω; simp [imp_iff_not_or])
    · filter_upwards [hE] with z hz hzA
      have := word_step z.1 z.2.1 z.2.2.1 hzA.1 hzA.2 hz
      show (((z.2.1 (signWord z.1 z.2.1 z.2.2.1 1) * z.2.2.1 1 : ℤˣ) : ℤ) : ℝ) = 1
      rw [this]; simp
  have hint : Integrable (signValue 1) (alternativeLaw 1 2 ν τ) :=
    Integrable.of_bound (measurable_signValue 1).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (abs_signValue 1 ω).le)
  have h1 := setIntegral_condExp (pastSigma_le 1) hint hA
  have h2 : ∫ ω in A, signDrift ν τ 1 ω ∂alternativeLaw 1 2 ν τ = 0 := by
    rw [integral_congr_ae (ae_restrict_of_ae h)]; simp
  have h3 : ∫ ω in A, signValue 1 ω ∂alternativeLaw 1 2 ν τ =
      (alternativeLaw 1 2 ν τ).real A := by
    rw [integral_congr_ae ((ae_restrict_iff' hA').2 hsign)]
    simp
  have h4 : (alternativeLaw 1 2 ν τ).real A = 0 := by rw [← h3, ← h1]; exact h2
  -- the event has positive probability
  have h5 : alternativeLaw 1 2 ν τ A ≠ 0 := by
    rw [alternativeLaw, hθ, Measure.map_apply measurable_buildRecord hA']
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := ({fun _ => 1} : Set (Fin 1 → ℤˣ)) ×ˢ
      (({fun _ => 1} : Set ((Fin 1 → ℤˣ) → ℤˣ)) ×ˢ
        (({fun _ => 1} : Set (Fin 2 → ℤˣ)) ×ˢ (Set.univ : Set (Fin 2 → R))))) ?_))
    · have s0 : signLaw 0 {1} ≠ 0 := by simp [signLaw]
      have s1 : signLaw 1 {1} ≠ 0 := by simp [signLaw]
      rw [ingredientLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton, measure_univ, mul_one]
      exact pos_iff_ne_zero.2 (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => s0)
        (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => s0)
          (Finset.prod_ne_zero_iff.2 fun _ _ => s1)))
    · rintro ⟨a, H, E, M⟩ ⟨ha, hH, hE', -⟩
      rw [Set.mem_singleton_iff] at ha hH hE'
      subst ha hH hE'
      exact ⟨rfl, by show (1 : ℤˣ) * 1 = 1; decide⟩
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h4
  exact h4.elim h5 (measure_ne_top _ _)

/-- Under fair signs, that is at strength zero, every conditional sign mean is zero. -/
theorem signDrift_holds (d : WordDesign) (t : Fin d.n) :
    signDrift (m := d.m) d.law 0 t =ᵐ[alternativeLaw d.m d.n d.law 0] 0 := by
  have := d.prob
  exact signDrift_fair d.law t

/-- The alternative at full strength differs from the law with fair signs. -/
theorem alternativeLaw_fails (ν : Measure R) [IsProbabilityMeasure ν] {τ : ℝ≥0}
    (hτ : √(pairClock 1 2) ≤ τ) : alternativeLaw 1 2 ν τ ≠ alternativeLaw 1 2 ν 0 := fun h => by
  refine signDrift_fails ν hτ ?_
  rw [signDrift, h]
  exact signDrift_fair ν 1

/-- At strength zero nothing is mixed in. -/
theorem crashFraction_holds (d : WordDesign) (r : ℝ) (t : Fin d.n) :
    crashFraction (m := d.m) d.law 0 r t =ᵐ[alternativeLaw d.m d.n d.law 0] 0 := by
  filter_upwards [signDrift_holds d t] with ω hω
  simp [crashFraction, hω]

/-- At full strength the fraction is not zero, for any magnitude `r > 0`. -/
theorem crashFraction_fails {r : ℝ} (hr : 0 < r) {τ : ℝ≥0} (hτ : √(pairClock 1 2) ≤ τ) :
    ¬ crashFraction (m := 1) (n := 2) (twoPoint 1 2 le_rfl le_rfl).law τ r 1
      =ᵐ[alternativeLaw 1 2 (twoPoint 1 2 le_rfl le_rfl).law τ] 0 := fun h => by
  have := (twoPoint 1 2 le_rfl le_rfl).prob
  refine signDrift_fails (twoPoint 1 2 le_rfl le_rfl).law hτ ?_
  have hc : 0 < rho (twoPoint 1 2 le_rfl le_rfl).law *
      √(secondMoment (twoPoint 1 2 le_rfl le_rfl).law) :=
    mul_pos rho_holds.2.1 (Real.sqrt_pos.2 (secondMoment_pos _))
  filter_upwards [h] with ω hω
  rw [crashFraction, Pi.zero_apply, div_eq_zero_iff] at hω
  have h0 := mul_nonneg hc.le (abs_nonneg
    (signDrift (twoPoint 1 2 le_rfl le_rfl).law τ (1 : Fin 2) ω))
  rcases hω with h1 | h1
  · exact abs_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hc.ne')
  · linarith

theorem power_holds (d : WordDesign) (a : ℝ) (τ : ℝ≥0) :
    power d.law (fun _ : Record d.radii m n => a) τ = a := by
  have := d.prob
  exact power_const d.law a τ

theorem power_fails (d : WordDesign) (τ : ℝ≥0) :
    power d.law (fun _ : Record d.radii m n => 1) τ ≠ 0 := by rw [power_holds]; norm_num

/-- A level-`α` test has power at most `α` at strength zero. -/
theorem power_zero (d : WordDesign) {α ζ : ℝ} (hζ : 0 ≤ ζ) {φ : Record d.radii d.m d.n → ℝ}
    (hφ : IsLevelTest α ζ φ) : power d.law φ 0 ≤ α := by
  have := d.prob
  exact power_zero_le hζ d.law d.finite_moment hφ

private theorem best_mem (d : WordDesign) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ζ : ℝ) (τ : ℝ≥0) :
    α ∈ {x | ∃ φ : Record d.radii d.m d.n → ℝ, IsLevelTest α ζ φ ∧ x = power d.law φ τ} :=
  ⟨fun _ => α, isLevelTest_holds h0 h1 ζ, (power_holds d α τ).symm⟩

theorem bestPower_holds (d : WordDesign) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ζ : ℝ) (τ : ℝ≥0) :
    α ≤ bestPower α ζ d.m d.n d.law τ ∧ bestPower α ζ d.m d.n d.law τ ≤ 1 := by
  have := d.prob
  have hb : ∀ x ∈ {x | ∃ φ : Record d.radii d.m d.n → ℝ, IsLevelTest α ζ φ ∧
      x = power d.law φ τ}, x ≤ 1 := by
    rintro x ⟨φ, hφ, rfl⟩
    exact (power_mem hφ.1 d.law τ).2
  exact ⟨le_csSup ⟨1, hb⟩ (best_mem d h0 h1 ζ τ), csSup_le ⟨α, best_mem d h0 h1 ζ τ⟩ hb⟩

theorem bestPower_fails (d : WordDesign) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (ζ : ℝ) (τ : ℝ≥0) :
    bestPower α ζ d.m d.n d.law τ ≠ 0 := (h0.trans_le (bestPower_holds d h0.le h1 ζ τ).1).ne'

/-- At strength zero the best power is the level. -/
theorem beta_holds (d : WordDesign) {α ζ : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hζ : 0 ≤ ζ) :
    d.beta α ζ 0 = α := by
  refine le_antisymm (csSup_le ⟨α, best_mem d h0 h1 ζ 0⟩ ?_) (bestPower_holds d h0 h1 ζ 0).1
  rintro x ⟨φ, hφ, rfl⟩
  exact power_zero d hζ hφ

theorem beta_fails (d : WordDesign) {α ζ : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (hζ : 0 ≤ ζ) :
    d.beta α ζ 0 ≠ 1 := by rw [beta_holds d h0 h1.le hζ]; exact h1.ne

theorem recordCurves_holds (d : WordDesign) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ζ : ℝ) :
    ContinuousMap.const ℝ≥0 α ∈ recordCurves α ζ d.m d.n d.law :=
  ⟨fun _ => α, isLevelTest_holds h0 h1 ζ, fun τ => (power_holds d α τ).symm⟩

/-- No level-`α` test with `α < 1` rejects surely under the alternatives. -/
theorem recordCurves_fails (d : WordDesign) {α ζ : ℝ} (h1 : α < 1) (hζ : 0 ≤ ζ) :
    ¬ ContinuousMap.const ℝ≥0 1 ∈ recordCurves α ζ d.m d.n d.law := by
  rintro ⟨φ, hφ, h⟩
  have h2 : (1 : ℝ) = power d.law φ 0 := h 0
  linarith [power_zero d hζ hφ]

theorem curves_holds (d : WordDesign) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ζ : ℝ) :
    ContinuousMap.const ℝ≥0 α ∈ d.curves α ζ := recordCurves_holds d h0 h1 ζ

theorem curves_fails (d : WordDesign) {α ζ : ℝ} (h1 : α < 1) (hζ : 0 ≤ ζ) :
    ¬ ContinuousMap.const ℝ≥0 1 ∈ d.curves α ζ := recordCurves_fails d h1 hζ

/-- The initial signs come first, and the sign of the pair with index `t` has position `m + t`. -/
theorem lineSign_holds (ω : Record R m n) (k : Fin m) (t : Fin n) :
    lineSign ω k = ω.1 k ∧ lineSign ω (m + t) = (ω.2 t).1 := by
  constructor
  · rw [lineSign, dite_eq_left k.2]
  · have h : m + t.1 - m < n := by have := t.2; omega
    have e : (⟨m + t.1 - m, h⟩ : Fin n) = t := Fin.ext (Nat.add_sub_cancel_left m t.1)
    rw [lineSign, dite_eq_right (by omega), dite_eq_left h, e]

theorem lineSign_fails (r : R) :
    lineSign ((fun _ => 1, fun _ => (-1, r)) : Record R 1 1) 1 ≠ 1 := by
  have := (lineSign_holds ((fun _ => 1, fun _ => (-1, r)) : Record R 1 1) 0 0).2
  rw [show 1 + ((0 : Fin 1) : ℕ) = 1 from rfl] at this
  rw [this]
  show (-1 : ℤˣ) ≠ 1
  decide

/-- The first word consists of the initial signs. -/
theorem recordWord_holds (ω : Record R m (n + 1)) : recordWord ω 0 = ω.1 := by
  funext k
  rw [recordWord, Fin.val_zero, zero_add]
  exact (lineSign_holds ω k 0).1

/-- The second word contains the first generated sign. -/
theorem recordWord_fails (r : R) :
    recordWord ((fun _ => 1, fun _ => (-1, r)) : Record R 1 2) 1 ≠ fun _ => 1 := fun h => by
  have h1 := congrFun h 0
  have h2 := (lineSign_holds ((fun _ => 1, fun _ => (-1, r)) : Record R 1 2) 0 0).2
  rw [recordWord] at h1
  have h3 : lineSign ((fun _ => 1, fun _ => (-1, r)) : Record R 1 2) 1 = -1 := h2
  have h4 : lineSign ((fun _ => 1, fun _ => (-1, r)) : Record R 1 2) 1 = 1 := h1
  rw [h3] at h4
  exact absurd h4 (by decide)

/-- When all signs are `1`, every earlier word agrees with the current one, and the score at the
time with index `t` is `t`. -/
theorem wordScore_holds (r : Fin n → R) (t : Fin n) :
    wordScore t ((fun _ => 1, fun s => (1, r s)) : Record R m n) = t := by
  have h1 : ∀ p, lineSign ((fun _ => 1, fun s => (1, r s)) : Record R m n) p = 1 := fun p => by
    rw [lineSign]; split_ifs <;> rfl
  have h2 : ∀ i, recordWord ((fun _ => 1, fun s => (1, r s)) : Record R m n) i = fun _ => 1 :=
    fun i => funext fun k => h1 _
  simp only [wordScore, h2, and_true, signValue, Units.val_one, Int.cast_one, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  congr 1
  rw [show (Finset.univ.filter fun i : Fin n => i < t) = Finset.Iio t by ext; simp, Fin.card_Iio]

theorem wordScore_fails (r : Fin 2 → R) :
    wordScore 1 ((fun _ => 1, fun s => (1, r s)) : Record R 1 2) ≠ 0 := by
  rw [wordScore_holds]; norm_num

/-- There are sequences of designs in each regime: `λ = 1`, `λ = 0` and `λ = ∞`. -/
theorem isRegime_holds : (∃ d, IsRegime d 1) ∧ (∃ d, IsRegime d 0) ∧ ∃ d, IsRegime d ⊤ :=
  ⟨⟨fun N => twoPoint (N + 1) (2 ^ (N + 1)) (by omega) (two_le_pow₂ N),
      isRegime_one (fun _ => rfl) fun _ => rfl⟩,
    ⟨fun N => twoPoint (3 * (N + 1)) (4 ^ (N + 1)) (by omega) (two_le_pow₄ N),
      isRegime_zero (fun _ => rfl) fun _ => rfl⟩,
    ⟨fun N => twoPoint (N + 1) (4 ^ (N + 1)) (by omega) (two_le_pow₄ N),
      isRegime_top (fun _ => rfl) fun _ => rfl⟩⟩

/-- A constant sequence of designs is in no regime. -/
theorem isRegime_fails (d : WordDesign) (lam : ℝ≥0∞) : ¬ IsRegime (fun _ => d) lam := fun h => by
  obtain ⟨N, hN⟩ := (h.length.eventually (eventually_gt_atTop d.n)).exists
  exact lt_irrefl _ hN

/-- A fixed two-point law has negligible tails. -/
theorem hasNegligibleTails_holds :
    HasNegligibleTails fun N => twoPoint (N + 1) (2 ^ (N + 1)) (by omega) (two_le_pow₂ N) := by
  refine hasNegligibleTails_of_le (K₀ := 2) fun N r hr => ?_
  rw [secondMoment_twoPoint]
  rcases hr with rfl | hr
  · norm_num
  · rw [show r = 2 from hr]; norm_num

/-- When mass `1 / k²` sits at the magnitude `k` and the remaining mass at the magnitude one, for
`k = 2, 3, …`, the tails are not negligible. -/
theorem hasNegligibleTails_fails : ¬ HasNegligibleTails fun N : ℕ =>
    pairDesign 1 2 le_rfl le_rfl (Set.Ioi 0) measurableSet_Ioi (fun _ h => Set.mem_Ioi.1 h)
      (1 / ((N : ℝ) + 2) ^ 2) (escaping_mem N) ⟨1, Set.mem_Ioi.2 one_pos⟩
      ⟨(N : ℝ) + 2, Set.mem_Ioi.2 (by positivity)⟩ := by
  intro h
  have h1 : ∀ K : ℝ, ENNReal.ofReal (1 / 2) ≤ limsup (fun N : ℕ => tailMoment
      (pairLaw (R := Set.Ioi 0) (1 / ((N : ℝ) + 2) ^ 2) ⟨1, Set.mem_Ioi.2 one_pos⟩
        ⟨(N : ℝ) + 2, Set.mem_Ioi.2 (by positivity)⟩) K) atTop := fun K => by
    refine le_limsup_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * |K|)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    refine escaping_tail N K ?_
    have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h2 : ENNReal.ofReal (1 / 2) ≤ 0 := ge_of_tendsto' h h1
  have h3 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.2 (by norm_num)
  exact absurd h2 (not_le.2 h3)

end Records

section Gaussianmodel

/-! ## Tests: channels and clocks -/

theorem score_holds : ∀ a : Score, a = .price ∨ a = .orth
  | .price => Or.inl rfl
  | .orth => Or.inr rfl

theorem score_fails : Score.price ≠ Score.orth := fun h => by cases h

theorem gaussianPaths_holds : ∃ S : GaussianPaths.{0}, IsProbabilityMeasure S.P :=
  gaussianPaths_exist.elim fun S => ⟨S, S.prob⟩

/-- The price motion with index `1` is not constantly zero at time one. -/
theorem gaussianPaths_fails.{u} (S : GaussianPaths.{u}) :
    ¬ S.W (.price, 1) 1 =ᵐ[S.P] fun _ => 0 := fun h => by
  have hl : HasLaw (S.W (.price, 1) 1) (gaussianReal 0 1) S.P :=
    (S.brownian (.price, 1)).toIsPreBrownianReal.hasLaw_eval 1
  exact not_bounded_of_normal hl 0 (h.mono fun _ hω => hω.le)

/-- Every index `j ≥ 1` is a channel at intermediate density. -/
theorem channel_holds (j : ℕ) (hj : 1 ≤ j) : ∃ c : Channel 1, c.1 = j :=
  ⟨⟨j, hj, fun h => by simp at h⟩, rfl⟩

/-- Only `j = 1` is a channel at `λ = 0`. -/
theorem channel_fails : ¬ ∃ c : Channel 0, c.1 ≠ 1 := fun ⟨c, h⟩ => h (c.2.2 (Or.inl rfl))

/-- Only `j = 1` is a channel at `λ = ∞`. -/
theorem channel_top_fails : ¬ ∃ c : Channel ⊤, c.1 ≠ 1 := fun ⟨c, h⟩ => h (c.2.2 (Or.inr rfl))

/-- Zero is never a channel. -/
theorem channel_zero_fails (lam : ℝ≥0∞) : ¬ ∃ c : Channel lam, c.1 = 0 :=
  fun ⟨c, h⟩ => by have := c.2.1; omega

theorem skellamProb_zero (j : ℕ) : skellamProb 0 j = if j = 0 then 1 else 0 := by
  have h0 : poissonMeasure 0 = Measure.dirac 0 := by
    refine Measure.ext_of_singleton fun k => ?_
    rw [poissonMeasure_singleton]
    rcases k with _ | k <;> simp
  rw [skellamProb, zero_div, h0, Measure.dirac_prod_dirac, measureReal_def, Measure.dirac_apply]
  by_cases hj : j = 0
  · simp [hj]
  · have : (0 : ℤ) ≠ j := fun h => hj (by exact_mod_cast h.symm)
    simp [hj, this]

/-- `U_0 = 0`. -/
theorem skellamProb_holds : skellamProb 0 0 = 1 := by rw [skellamProb_zero]; simp

theorem skellamProb_fails : skellamProb 0 0 ≠ 0 := by rw [skellamProb_holds]; norm_num

theorem clockDensity_holds (x : ℝ) : clockDensity 0 1 x = 2 * x ∧ clockDensity ⊤ 1 x = 2 * x ∧
    clockDensity 1 1 x = 2 * skellamProb x.toNNReal 1 := by
  refine ⟨clockDensity_endpoint (Or.inl rfl) 1 x, clockDensity_endpoint (Or.inr rfl) 1 x, ?_⟩
  simp [clockDensity]

theorem clockDensity_fails : clockDensity 0 1 1 ≠ 1 := by
  rw [(clockDensity_holds 1).1]; norm_num

theorem clock_holds (x : ℝ) : (clock 0 1 x : ℝ) = x ^ 2 := clock_endpoint (Or.inl rfl) 1 x

theorem clock_fails : clock 0 1 1 ≠ 0 := fun h => by
  have := clock_holds 1
  rw [h] at this
  norm_num at this

theorem driftBound_holds (ζ : ℝ) (j : ℕ) :
    driftBound ζ 0 1 = ζ ∧ driftBound ζ ⊤ 1 = 0 ∧ driftBound ζ 1 j = ζ / j := by
  simp [driftBound]

theorem driftBound_fails : driftBound 1 1 2 ≠ driftBound 1 1 1 := by
  rw [(driftBound_holds 1 2).2.2, (driftBound_holds 1 1).2.2]; norm_num

/-! ## Tests: paths, simple fields and densities

Here `S` is any space of independent Brownian motions and `c₁` is the only channel at `λ = 0`. -/

universe u

variable (S : GaussianPaths.{u})

/-- The only channel at `λ = 0`. -/
abbrev c₁ : Channel 0 := ⟨1, le_rfl, fun _ => rfl⟩

/-- At `λ = 0` the paths start at zero and are standard normal at time one. -/
theorem path_holds (a : Score) :
    S.path 0 a c₁ 0 =ᵐ[S.P] (fun _ => 0) ∧ HasLaw (S.path 0 a c₁ 1) (gaussianReal 0 1) S.P :=
  ⟨path_zero_ae S 0 a c₁, path_one_law_endpoint S (Or.inl rfl) a c₁⟩

theorem path_fails (a : Score) : ¬ S.path 0 a c₁ 1 =ᵐ[S.P] fun _ => 0 := fun h =>
  not_bounded_of_normal (path_holds S a).2 0 (h.mono fun _ hω => hω.le)

theorem pathSigma_holds (a : Score) : Measurable[GaussianPaths.pathSigma S 0] (S.path 0 a c₁ 1) :=
  measurable_path_pathSigma S 0 a c₁ ⟨zero_le_one, le_rfl⟩

/-- The observed paths are not trivial. -/
theorem pathSigma_fails : GaussianPaths.pathSigma S 0 ≠ ⊥ := fun h => by
  have h1 := pathSigma_holds S .price
  rw [h] at h1
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure S.P
  refine not_bounded_of_normal (path_holds S .price).2 (S.path 0 .price c₁ 1 ω₀)
    (ae_of_all _ fun ω => ?_)
  have h2 := h1 (measurableSet_singleton (S.path 0 .price c₁ 1 ω₀))
  rcases MeasurableSpace.measurableSet_bot_iff.1 h2 with h3 | h3
  · exact absurd (show ω₀ ∈ (∅ : Set S.Ω) from h3 ▸ rfl) (Set.notMem_empty _)
  · have h4 : ω ∈ S.path 0 .price c₁ 1 ⁻¹' {S.path 0 .price c₁ 1 ω₀} := h3 ▸ Set.mem_univ ω
    exact le_of_eq h4

/-- The clipped price path at time one, a bounded continuous function of one path value. -/
theorem isPastCylinder_holds :
    GaussianPaths.IsPastCylinder S 0 1 fun ω => max (-1) (min 1 (S.path 0 .price c₁ 1 ω)) := by
  refine ⟨1, fun _ => .price, fun _ => c₁, fun _ => 1,
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y : Fin 1 → ℝ => max (-1) (min 1 (y 0)))
      (by fun_prop) 1 fun y => ?_, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ => rfl⟩
  exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The same variable is not a function of the past at time zero: a simple field cannot look
ahead. -/
theorem isPastCylinder_fails :
    ¬ GaussianPaths.IsPastCylinder S 0 0 fun ω => max (-1) (min 1 (S.path 0 .price c₁ 1 ω)) := by
  rintro ⟨N, a, j, s, F, hs, hF⟩
  have h0 : ∀ i, s i = 0 := fun i => le_antisymm (hs i).2 (hs i).1
  have hz : ∀ᵐ ω ∂S.P, ∀ i, S.path 0 (a i) (j i) (s i) ω = 0 := by
    refine ae_all_iff.2 fun i => ?_
    rw [h0 i]; exact path_zero_ae S 0 (a i) (j i)
  have hc : ∀ᵐ ω ∂S.P, max (-1) (min 1 (S.path 0 .price c₁ 1 ω)) = F 0 := by
    filter_upwards [hz] with ω hω
    exact (hF ω).trans (congrArg F (funext hω))
  have hc0 : S.P {ω | ¬ max (-1) (min 1 (S.path 0 .price c₁ 1 ω)) = F 0} = 0 := ae_iff.1 hc
  have hl := (path_holds S .price).2
  have p1 := normal_Ioc_pos hl (show (-3 : ℝ) < -2 by norm_num)
  have p2 := normal_Ioc_pos hl (show (2 : ℝ) < 3 by norm_num)
  have e1 : F 0 = -1 := by
    by_contra hne
    refine p1 (measure_mono_null (fun ω hω => ?_) hc0)
    intro h
    refine hne ?_
    rw [← h, min_eq_right (by linarith [hω.2]), max_eq_left (by linarith [hω.2])]
  have e2 : F 0 = 1 := by
    by_contra hne
    refine p2 (measure_mono_null (fun ω hω => ?_) hc0)
    intro h
    refine hne ?_
    rw [← h, min_eq_left (by linarith [hω.1])]; norm_num
  rw [e1] at e2; norm_num at e2

/-- The constant simple field `c` in the single channel `c₁`. Its integral and its energy are the
expected ones. -/
theorem simpleField_holds (c : ℝ) : ∃ u : SimpleField S 0, u.supp = {c₁} ∧
    (∀ i j ω, u.coeff i j ω = c) ∧
    (∀ a ω, u.integral a ω = c * (S.path 0 a c₁ 1 ω - S.path 0 a c₁ 0 ω)) ∧
    ∀ ω, u.energy ω = c ^ 2 := by
  refine ⟨constField S 0 {c₁} c, rfl, fun _ _ _ => rfl, fun a ω => ?_, fun ω => ?_⟩
  · rw [constField_integral, Finset.sum_singleton]
  · rw [constField_energy, Finset.sum_singleton, clock_holds]; ring

/-- A partition of `[0, 1]` has at least one interval. -/
theorem simpleField_fails (lam : ℝ≥0∞) : ¬ ∃ u : SimpleField S lam, u.size = 0 := by
  rintro ⟨u, hu⟩
  have h : (0 : Fin (u.size + 1)) = Fin.last u.size := Fin.ext (by simp [hu])
  have := u.time_last
  rw [← h, u.time_zero] at this
  exact zero_ne_one this

theorem integral_holds : ∃ u : SimpleField S 0, ∀ a ω,
    u.integral a ω = S.path 0 a c₁ 1 ω - S.path 0 a c₁ 0 ω := by
  obtain ⟨u, -, -, h, -⟩ := simpleField_holds S 1
  exact ⟨u, fun a ω => by rw [h, one_mul]⟩

theorem integral_fails :
    ¬ ∀ u : SimpleField S 0, u.integral .price =ᵐ[S.P] fun _ => 0 := fun h => by
  obtain ⟨u, hu⟩ := integral_holds S
  refine path_fails S .price ?_
  filter_upwards [h u, (path_holds S .price).1] with ω h1 h2
  rw [hu, h2, sub_zero] at h1
  exact h1

theorem energy_holds : ∃ u : SimpleField S 0, ∀ ω, u.energy ω = 9 := by
  obtain ⟨u, -, -, -, h⟩ := simpleField_holds S 3
  exact ⟨u, fun ω => by rw [h]; norm_num⟩

theorem energy_fails : ¬ ∀ (u : SimpleField S 0) (ω : S.Ω), u.energy ω = 0 := fun h => by
  obtain ⟨u, hu⟩ := energy_holds S
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure S.P
  have := hu ω
  rw [h u ω] at this
  norm_num at this

theorem isBounded_holds : ∃ u : SimpleField S 0, u.IsBounded 1 ∧ ∀ i j ω, u.coeff i j ω = -1 := by
  obtain ⟨u, -, h, -⟩ := simpleField_holds S (-1)
  refine ⟨u, fun i j _ ω => ?_, h⟩
  rw [h, j.2.2 (Or.inl rfl), (driftBound_holds 1 1).1]; norm_num

/-- The field `2` violates the bound for `ζ = 1`. -/
theorem isBounded_fails : ¬ ∀ u : SimpleField S 0, u.IsBounded 1 := fun h => by
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure S.P
  have h1 := h (constField S 0 {c₁} 2) (0 : Fin 1) c₁ (Finset.mem_singleton_self _) ω
  have h2 : |(2 : ℝ)| ≤ 1 := by rwa [(driftBound_holds 1 1).1] at h1
  norm_num at h2

/-- For constant fields `a` and `b` the null density is the explicit normal density ratio. -/
theorem nullDensity_holds (a b : ℝ) : ∃ u w : SimpleField S 0, ∀ᵐ ω ∂S.P,
    nullDensity u w ω = Real.exp (a * S.path 0 .price c₁ 1 ω + b * S.path 0 .orth c₁ 1 ω -
      (a ^ 2 + b ^ 2) / 2) := by
  obtain ⟨u, -, -, hu, hu'⟩ := simpleField_holds S a
  obtain ⟨w, -, -, hw, hw'⟩ := simpleField_holds S b
  refine ⟨u, w, ?_⟩
  filter_upwards [(path_holds S .price).1, (path_holds S .orth).1] with ω h1 h2
  rw [nullDensity, hu, hw, hu', hw', h1, h2, sub_zero, sub_zero]

theorem nullDensity_fails (u w : SimpleField S 0) (ω : S.Ω) : nullDensity u w ω ≠ 0 :=
  (Real.exp_pos _).ne'

theorem endSum_holds (a : Score) : GaussianPaths.endSum S 0 a =ᵐ[S.P] S.path 0 a c₁ 1 :=
  endSum_endpoint (Or.inl rfl) a

theorem endSum_fails (a : Score) : GaussianPaths.endSum S 0 a ≠ 0 := fun h => by
  refine path_fails S a ?_
  filter_upwards [endSum_holds S a, Lp.coeFn_zero ℝ 2 S.P] with ω h1 h2
  rw [← h1, h, h2]; rfl

theorem altDensity_holds (ρ : ℝ) (τ : ℝ≥0) : ∀ᵐ ω ∂S.P,
    GaussianPaths.altDensity S 0 ρ τ ω = Real.exp (τ * (ρ * S.path 0 .price c₁ 1 ω +
      √(1 - ρ ^ 2) * S.path 0 .orth c₁ 1 ω) - (τ : ℝ) ^ 2 / 2) := by
  filter_upwards [endSum_holds S .price, endSum_holds S .orth] with ω h1 h2
  rw [GaussianPaths.altDensity, h1, h2]

theorem altDensity_fails (ρ : ℝ) (τ : ℝ≥0) (ω : S.Ω) :
    GaussianPaths.altDensity S 0 ρ τ ω ≠ 0 :=
  (Real.exp_pos _).ne'

/-! ## Tests: feasible tests, regions and duality -/

theorem isFeasible_holds {α : ℝ} (h0 : 0 ≤ α) (ζ : ℝ) (lam : ℝ≥0∞) :
    GaussianPaths.IsFeasible S α ζ lam fun _ => 0 := isFeasible_zero h0 ζ

/-- A test that always rejects has size one. -/
theorem isFeasible_fails {α : ℝ} (h1 : α < 1) (ζ : ℝ) (lam : ℝ≥0∞) :
    ¬ GaussianPaths.IsFeasible S α ζ lam fun _ => 1 := fun h => by
  have := IsFeasible.integral_le h
  simp at this
  linarith

theorem region_holds {α : ℝ} (h0 : 0 ≤ α) (ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) :
    ContinuousMap.const ℝ≥0 0 ∈ GaussianPaths.region S α ζ lam ρ :=
  ⟨fun _ => 0, isFeasible_holds S h0 ζ lam, fun τ => by simp⟩

theorem region_fails {α : ℝ} (h1 : α < 1) (ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) :
    ¬ ContinuousMap.const ℝ≥0 1 ∈ GaussianPaths.region S α ζ lam ρ := fun h => by
  have : (1 : ℝ) ≤ α := region_zero_le h
  linarith

/-! ## Tests: the limiting best power -/

theorem normalCDF_holds : StrictMono normalCDF ∧ ∀ x, 0 < normalCDF x ∧ normalCDF x < 1 :=
  ⟨normalCDF_strictMono, fun x => ⟨normalCDF_pos x, normalCDF_lt_one x⟩⟩

theorem normalCDF_fails (x : ℝ) : normalCDF x ≠ 1 := (normalCDF_lt_one x).ne

theorem normalQuantile_holds {b : ℝ} (h0 : 0 < b) (h1 : b < 1) :
    normalCDF (normalQuantile b) = b := normalCDF_normalQuantile h0 h1

theorem normalQuantile_fails : normalQuantile (normalCDF 1) ≠ 0 := by
  rw [normalQuantile_normalCDF]; norm_num

/-- The shift at the two extreme densities, and the shift at strength zero for every density. -/
theorem limitShift_holds {ζ : ℝ} (hζ : 0 ≤ ζ) (ρ : ℝ) (τ : ℝ≥0) (lam : ℝ≥0∞) :
    limitShift ζ 0 ρ τ = max (ρ * τ - ζ) 0 ∧ limitShift ζ ⊤ ρ τ = ρ * τ ∧
      limitShift ζ lam ρ 0 = 0 := by
  refine ⟨by simp [limitShift], by simp [limitShift], ?_⟩
  rw [limitShift]
  split_ifs <;> simp [hζ]

/-- The limiting case `ζ = 0` of the formula for `0 < λ < ∞`: since `E U_y² = y`, the shift is then
`ρ τ` at every density, as it is for `λ = ∞`. -/
theorem limitShift_zero_cap {ρ : ℝ} (hρ : 0 ≤ ρ) (τ : ℝ≥0) (lam : ℝ≥0∞) :
    limitShift 0 lam ρ τ = ρ * τ := by
  have h0 : 0 ≤ ρ * τ := mul_nonneg hρ τ.2
  rw [limitShift]
  split_ifs with h1 h2
  · rw [sub_zero, max_eq_left h0]
  · rfl
  · have hl : 0 < lam.toReal := ENNReal.toReal_pos h1 h2
    have e : ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∫ a : ℕ × ℕ, max (ρ * τ * |(a.1 : ℝ) - (a.2 : ℝ)| - 0) 0 ^ 2
        ∂((poissonMeasure (lam.toNNReal * x.toNNReal / 2)).prod
          (poissonMeasure (lam.toNNReal * x.toNNReal / 2))) = (ρ * τ) ^ 2 * lam.toReal * x := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have e1 : ∀ a : ℕ × ℕ, max (ρ * τ * |(a.1 : ℝ) - (a.2 : ℝ)| - 0) 0 ^ 2 =
          (ρ * τ) ^ 2 * ((a.1 : ℝ) - a.2) ^ 2 := fun a => by
        rw [sub_zero, max_eq_left (mul_nonneg h0 (abs_nonneg _)), mul_pow, sq_abs]
      simp only [e1]
      rw [integral_const_mul, Wiener.integral_diff_sq]
      push_cast
      rw [Real.coe_toNNReal _ hx.1]
      ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul, integral_id]
    rw [show 2 / lam.toReal * ((ρ * τ) ^ 2 * lam.toReal * ((1 ^ 2 - 0 ^ 2) / 2)) = (ρ * τ) ^ 2 by
      field_simp; ring]
    exact Real.sqrt_sq h0

/-- For `λ = 0`, `ζ = 1` and `ρ τ = 2` the shift is one. -/
theorem limitShift_fails : limitShift 1 0 (1 / 2) 4 ≠ 0 := by
  rw [(limitShift_holds zero_le_one (1 / 2) 4 0).1]; norm_num

end Gaussianmodel

section Witnesses

/-! ## Witnesses for the hypotheses -/

/-- The level used by the witnesses. -/
private theorem half_mem : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num

theorem memLp_two_nonvacuous :
    ∃ (_ : GaussianPaths.{0}) (_ : Score × ℕ) (_ : ℝ≥0), True := by
  obtain ⟨S⟩ := gaussianPaths_exist
  exact ⟨S, (.price, 1), 1, trivial⟩

theorem marked_word_power_nonvacuous :
    ∃ (_ : GaussianPaths.{0}) (α ζ : ℝ) (_ : 0 < α ∧ α < 1) (_ : 0 < ζ), True := by
  obtain ⟨S⟩ := gaussianPaths_exist
  exact ⟨S, 1 / 2, 1, half_mem, one_pos, trivial⟩

/-- The hypotheses of the first statement of part (A) hold together at the level `1/2`, at the
largest strength `τ = √h > 0`, for the constant test `1/2`. -/
theorem part_A_nonvacuous : ∃ (d : WordDesign) (τ : ℝ≥0) (_ : 0 < τ) (_ : (τ : ℝ) ≤ √d.h) (r : ℝ)
    (_ : r ∈ d.radii) (φ : Record d.radii d.m d.n → ℝ) (_ : IsTest φ),
    ∀ Q : Measure (Record d.radii d.m d.n), IsMartingaleLaw Q → ∫ ω, φ ω ∂Q ≤ 1 / 2 := by
  refine ⟨twoPoint 1 2 le_rfl le_rfl, ⟨√(twoPoint 1 2 le_rfl le_rfl).h, Real.sqrt_nonneg _⟩,
    Real.sqrt_pos.2 (WordDesign.h_pos _), le_rfl, 2, Or.inr rfl, fun _ => 1 / 2, isTest_holds,
    fun Q hQ => ?_⟩
  have := hQ.1
  simp

/-- The hypotheses of the second statement of part (A) hold together, with unbounded allowed
magnitudes and a law concentrated at `1`. -/
theorem part_A_unbounded_nonvacuous : ∃ (d : WordDesign) (τ : ℝ≥0) (_ : 0 < τ),
    supRadius d.radii = ⊤ ∧ (τ : ℝ) ≤ √d.h :=
  ⟨unitDesign 1 2 le_rfl le_rfl (Set.Ioi 0) measurableSet_Ioi (fun _ h => Set.mem_Ioi.1 h)
      (Set.mem_Ioi.2 one_pos), ⟨√(pairClock 1 2), Real.sqrt_nonneg _⟩,
    Real.sqrt_pos.2 (pairClock_pos le_rfl), supRadius_holds.2, le_rfl⟩

private theorem mem_wide {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ∈ Set.Icc (1 : ℝ) n :=
  ⟨le_rfl, by exact_mod_cast (by omega : 1 ≤ n)⟩

/-- The design with allowed magnitudes `[1, n]` and law concentrated at `1`. -/
private noncomputable def wide (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) : WordDesign :=
  unitDesign m n hm hn (Set.Icc 1 n) measurableSet_Icc (fun _ h => one_pos.trans_le h.1)
    (mem_wide hn)

private theorem wide_ratio {d : ℕ → WordDesign} {lam : ℝ≥0∞} (hd : IsRegime d lam)
    (h : ∀ N, ∃ m n hm hn, d N = wide m n hm hn) :
    Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 ⊤) ∧ ∀ N, supRadius (d N).radii ≠ ⊤ := by
  refine ⟨tendsto_radiusRatio_top hd (fun N => ?_) fun N => ?_, fun N => ?_⟩
  · obtain ⟨m, n, hm, hn, e⟩ := h N
    rw [e]
    exact ⟨by exact_mod_cast (by omega : 1 ≤ n), le_rfl⟩
  · obtain ⟨m, n, hm, hn, e⟩ := h N
    rw [e]
    exact secondMoment_unitDesign _ _ _ _ _ _ _ _
  · obtain ⟨m, n, hm, hn, e⟩ := h N
    rw [e]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (supRadius_le (C := n) fun r hr => hr.2)

/-- The hypotheses of part (B) hold together at each of the densities `1`, `0` and `∞`, even with
bounded allowed magnitudes at every `N`. -/
theorem part_B_nonvacuous : ∀ lam ∈ ({1, 0, ⊤} : Set ℝ≥0∞), ∃ d : ℕ → WordDesign, IsRegime d lam ∧
    Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 ⊤) ∧ ∀ N, supRadius (d N).radii ≠ ⊤ := by
  rintro lam (rfl | rfl | rfl)
  · have h := isRegime_one (d := fun N => wide (N + 1) (2 ^ (N + 1)) (by omega) (two_le_pow₂ N))
      (fun _ => rfl) fun _ => rfl
    exact ⟨_, h, wide_ratio h fun N => ⟨_, _, _, _, rfl⟩⟩
  · have h := isRegime_zero (d := fun N => wide (3 * (N + 1)) (4 ^ (N + 1)) (by omega)
      (two_le_pow₄ N)) (fun _ => rfl) fun _ => rfl
    exact ⟨_, h, wide_ratio h fun N => ⟨_, _, _, _, rfl⟩⟩
  · have h := isRegime_top (d := fun N => wide (N + 1) (4 ^ (N + 1)) (by omega) (two_le_pow₄ N))
      (fun _ => rfl) fun _ => rfl
    exact ⟨_, h, wide_ratio h fun N => ⟨_, _, _, _, rfl⟩⟩

private theorem twoPoint_facts {d : ℕ → WordDesign} {lam : ℝ≥0∞} (hd : IsRegime d lam)
    (h : ∀ N, ∃ m n hm hn, d N = twoPoint m n hm hn) :
    Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 0) ∧
      ∃ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < 1), Tendsto (fun N => rho (d N).law) atTop (𝓝 ρ) ∧
        HasNegligibleTails d := by
  have h2 : ∀ N, ∀ r ∈ (d N).radii, 0 < r ∧ r ≤ 2 := fun N => by
    obtain ⟨m, n, hm, hn, e⟩ := h N
    rw [e]
    rintro r (rfl | hr)
    · norm_num
    · rw [show r = 2 from hr]; norm_num
  have hv : ∀ N, secondMoment (d N).law = 5 / 2 := fun N => by
    obtain ⟨m, n, hm, hn, e⟩ := h N
    rw [e, secondMoment_twoPoint]
  refine ⟨tendsto_radiusRatio_zero hd (fun N r hr => (h2 N r hr).2) (by norm_num : (0 : ℝ) < 5 / 2)
    fun N => (hv N).ge, _, rho_twoPoint_mem.1, rho_twoPoint_mem.2, ?_, ?_⟩
  · refine tendsto_const_nhds.congr fun N => ?_
    obtain ⟨m, n, hm, hn, e⟩ := h N
    rw [e, rho_twoPoint]
  · refine hasNegligibleTails_of_le (K₀ := 2) fun N r hr => ?_
    rw [hv]
    nlinarith [h2 N r hr]

/-- The hypotheses of part (C) hold together at each of the densities `1`, `0` and `∞`. -/
theorem part_C_nonvacuous : ∀ lam ∈ ({1, 0, ⊤} : Set ℝ≥0∞), ∃ d : ℕ → WordDesign, IsRegime d lam ∧
    Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 0) ∧
      ∃ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < 1), Tendsto (fun N => rho (d N).law) atTop (𝓝 ρ) ∧
        HasNegligibleTails d := by
  rintro lam (rfl | rfl | rfl)
  · have h := isRegime_one (d := fun N => twoPoint (N + 1) (2 ^ (N + 1)) (by omega)
      (two_le_pow₂ N)) (fun _ => rfl) fun _ => rfl
    exact ⟨_, h, twoPoint_facts h fun N => ⟨_, _, _, _, rfl⟩⟩
  · have h := isRegime_zero (d := fun N => twoPoint (3 * (N + 1)) (4 ^ (N + 1)) (by omega)
      (two_le_pow₄ N)) (fun _ => rfl) fun _ => rfl
    exact ⟨_, h, twoPoint_facts h fun N => ⟨_, _, _, _, rfl⟩⟩
  · have h := isRegime_top (d := fun N => twoPoint (N + 1) (4 ^ (N + 1)) (by omega)
      (two_le_pow₄ N)) (fun _ => rfl) fun _ => rfl
    exact ⟨_, h, twoPoint_facts h fun N => ⟨_, _, _, _, rfl⟩⟩

theorem sign_drift_formula_nonvacuous :
    ∃ (d : WordDesign) (τ : ℝ≥0) (_ : (τ : ℝ) < √d.h) (_ : Fin d.n), True :=
  ⟨twoPoint 1 2 le_rfl le_rfl, 0, Real.sqrt_pos.2 (WordDesign.h_pos _), (0 : Fin 2), trivial⟩

theorem record_power_curves_nonvacuous : ∃ (_ : WordDesign) (_ : ℝ) (_ : ℝ), True :=
  ⟨twoPoint 1 2 le_rfl le_rfl, 1 / 2, 1, trivial⟩

theorem gaussian_model_well_defined_nonvacuous :
    ∃ (_ : GaussianPaths.{0}) (ζ : ℝ) (_ : 0 < ζ) (_ : ℝ≥0∞) (ρ : ℝ) (_ : 0 < ρ ∧ ρ < 1), True := by
  obtain ⟨S⟩ := gaussianPaths_exist
  exact ⟨S, 1, one_pos, 1, 1 / 2, half_mem, trivial⟩

end Witnesses

end ConditionalDriftTestPower.Sanity
