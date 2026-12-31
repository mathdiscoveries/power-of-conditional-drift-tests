/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.RecordDefs
public import ConditionalDriftTestPower.Clocks
public import ConditionalDriftTestPower.Increments
public import ConditionalDriftTestPower.Wiener

/-!
# Path values on the record and in the Gaussian model
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {R : Set ℝ} {lam : ℝ≥0∞} {m n : ℕ}

/-- The observed statistics: the total score `G` is `none`, and the value at time `x` of the path of
kind `a` in channel `j` is `some (a, j, x)`. -/
abbrev Elem (lam : ℝ≥0∞) : Type := Option (Score × Channel lam × Set.Icc (0 : ℝ) 1)

/-- The magnitude factor of a statistic. The factors `g` of the price scores and of the orthogonal
scores are given: each score is the sign times its factor. -/
def elemMag (g : Score → R → ℝ) : Elem lam → R → ℝ
  | none, _ => 1
  | some z, r => g z.1 r

/-- The predictable factor of a statistic on the record. -/
noncomputable def elemCoef (ω : Record R m n) : Elem lam → ℕ → ℝ
  | none, t => score ω t
  | some z, t => if t < ⌊(n : ℝ) * z.2.2⌋₊ then chanScore lam z.2.1.1 ω t else 0

/-- The value of each statistic on the record, for scores with the magnitude factors `g`. -/
noncomputable def recEval (g : Score → R → ℝ) (ω : Record R m n) (e : Elem lam) : ℝ :=
  ∑ t ∈ Finset.range n, inc (fun t ω r => elemCoef ω e t * elemMag g e r) t ω

/-- The value of each statistic in the Gaussian model. -/
noncomputable def gaussEval (S : GaussianPaths.{u}) (ρ : ℝ) (ω : S.Ω) : Elem lam → ℝ
  | none => ρ * S.endSum lam .price ω + √(1 - ρ ^ 2) * S.endSum lam .orth ω
  | some z => S.path lam z.1 z.2.1 z.2.2 ω

/-- The deterministic field whose integral is the statistic. -/
noncomputable def elemField (ρ : ℝ) : Elem lam → Score × Channel lam × ℝ → ℝ
  | none => altField lam ρ 1
  | some z => Set.indicator (Wiener.box z.1 z.2.1 (Set.Ioc 0 z.2.2.1)) fun _ => 1

/-- The coordinates of a statistic along the two kinds of scores. -/
noncomputable def load (ρ : ℝ) : Elem lam → Score → ℝ
  | none, .price => ρ
  | none, .orth => √(1 - ρ ^ 2)
  | some z, a => if z.1 = a then 1 else 0

open Classical in
/-- The common clock time of two statistics. -/
noncomputable def overlap : Elem lam → Elem lam → ℝ
  | none, none => 1
  | none, some z => clock lam z.2.1.1 z.2.2
  | some z, none => clock lam z.2.1.1 z.2.2
  | some z, some z' => if z.2.1 = z'.2.1 then clock lam z.2.1.1 (min z.2.2.1 z'.2.2.1) else 0

theorem memLp_elemField (ρ : ℝ) (e : Elem lam) :
    MemLp (elemField ρ e) 2 (chanMeasure lam) := by
  match e with
  | none => exact memLp_altField ρ 1
  | some z => exact Wiener.memLp_box _ _ measurableSet_Ioc

theorem gaussEval_ae (S : GaussianPaths.{u}) (ρ : ℝ) (e : Elem lam) :
    (fun ω => gaussEval S ρ ω e) =ᵐ[S.P] wint S lam (elemField ρ e) := by
  match e with
  | none =>
    have h := wint_const (S := S) (lam := lam) (ρ) (√(1 - ρ ^ 2))
    have e1 : elemField (lam := lam) ρ none = pairField (fun _ => ρ) fun _ => √(1 - ρ ^ 2) := by
      simp [elemField, altField]
    rw [e1, h]
    filter_upwards [Lp.coeFn_add (ρ • S.endSum lam .price) (√(1 - ρ ^ 2) • S.endSum lam .orth),
      Lp.coeFn_smul (ρ) (S.endSum lam .price), Lp.coeFn_smul (√(1 - ρ ^ 2)) (S.endSum lam .orth)]
      with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl
  | some (a, j, x) =>
    have h := wint_indicator (S := S) a j le_rfl x.2.1 x.2.2
    refine EventuallyEq.symm (EventuallyEq.trans h ?_)
    filter_upwards [path_zero_ae S lam a j] with ω h0
    simp [gaussEval, h0]

/-- The products of the fields have the same factors as the products of the statistics. -/
theorem integral_elemField_mul {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (e e' : Elem lam) :
    ∫ z, elemField ρ e z * elemField ρ e' z ∂chanMeasure lam =
      (load ρ e .price * load ρ e' .price + load ρ e .orth * load ρ e' .orth) * overlap e e' := by
  have hbox : ∀ (a : Score) (j : Channel lam) (x : Set.Icc (0 : ℝ) 1),
      ∫ z, Set.indicator (Wiener.box a j (Set.Ioc 0 x.1)) (fun _ => (1 : ℝ)) z *
        altField lam ρ 1 z ∂chanMeasure lam =
      (load (lam := lam) ρ none a) * clock lam j.1 x := fun a j x => by
    have e0 : ∀ z, Set.indicator (Wiener.box a j (Set.Ioc 0 x.1)) (fun _ => (1 : ℝ)) z *
        altField lam ρ 1 z = Set.indicator (Wiener.box a j (Set.Ioc 0 x.1))
          (fun _ => load (lam := lam) ρ none a) z := fun z => by
      by_cases hz : z ∈ Wiener.box a j (Set.Ioc 0 x.1)
      · obtain ⟨b, y⟩ := z
        have hb : b = a := hz.1
        subst hb
        have hz' : (b, y) ∈ Wiener.box b j (Set.Ioc 0 x.1) := hz
        rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz']
        cases b <;> simp [altField, pairField, load]
      · simp [hz]
    simp only [e0]
    rw [integral_indicator_const _ (Wiener.measurableSet_box a j measurableSet_Ioc),
      measureReal_def, Wiener.chanMeasure_box a j le_rfl x.2.1 x.2.2, clock_zero]
    simp [mul_comm]
  match e, e' with
  | none, none =>
    have h := integral_altField_sq (lam := lam) hρ 1
    have h2 : ρ ^ 2 + √(1 - ρ ^ 2) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])]; ring
    simp only [elemField, overlap, load, ← pow_two, h, h2]
    simp
  | none, some (a, j, x) =>
    simp only [elemField, mul_comm (altField lam ρ 1 _), hbox, overlap]
    cases a <;> simp [load]
  | some (a, j, x), none =>
    simp only [elemField, hbox, overlap]
    cases a <;> simp [load]
  | some (a, j, x), some (b, k, y) =>
    have := Wiener.isFiniteMeasure_chan lam
    have h := Wiener.inner_boxVec lam (a, j, x) (b, k, y)
    rw [Wiener.boxVec, Wiener.boxVec, inner_toLp_toLp] at h
    simp only [elemField, overlap]
    rw [h]
    cases a <;> cases b <;> by_cases hjk : j = k <;> simp [load, hjk]

/-! ### The limits of the pairings -/

variable {ι : Type*} {l : Filter ι}

theorem pastDep_elemCoef (e : Elem lam) (t : ℕ) :
    PastDep t fun ω : Record R m n => elemCoef ω e t := by
  match e with
  | none => exact pastDep_score t
  | some z =>
    show PastDep t fun ω : Record R m n =>
      if t < ⌊(n : ℝ) * z.2.2⌋₊ then chanScore lam z.2.1.1 ω t else 0
    split_ifs
    · exact pastDep_chanScore lam _ t
    · exact PastDep.const 0

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_elemCoef (e : Elem lam) (t : ℕ) {A : Type*} [MeasurableSpace A]
    {k : A → Record R m n} (hk : Measurable k) : Fine fun a => elemCoef (k a) e t := by
  match e with
  | none => exact fine_score t hk
  | some z =>
    show Fine fun a => if t < ⌊(n : ℝ) * z.2.2⌋₊ then chanScore lam z.2.1.1 (k a) t else 0
    exact Fine.ite_const (fun _ => fine_chanScore lam _ t hk) fun _ => Fine.const 0

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_elemMag {g : Score → R → ℝ} (hg : ∀ a, Fine (g a)) (e : Elem lam) {A : Type*}
    [MeasurableSpace A] {k : A → R} (hk : Measurable k) : Fine fun a => elemMag g e (k a) := by
  match e with
  | none => exact Fine.const 1
  | some z => exact (hg z.1).app hk

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_elemMag' {g : Score → R → ℝ} (hg : ∀ a, Fine (g a)) (e : Elem lam) :
    Fine (elemMag g e) := fine_elemMag hg e measurable_id

theorem predictable_elem {g : Score → R → ℝ} (hg : ∀ a, Fine (g a)) (e : Elem lam) :
    Predictable (m := m) (n := n) fun t ω r => elemCoef ω e t * elemMag g e r :=
  ⟨fun t r => (pastDep_elemCoef e t).comp fun x => x * elemMag g e r, fun t => of_shape⟩

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_recEval {g : Score → R → ℝ} (hg : ∀ a, Fine (g a)) (e : Elem lam) {A : Type*}
    [MeasurableSpace A] {k : A → Record R m n} (hk : Measurable k) :
    Fine fun a => recEval g (k a) e := by
  have h := predictable_elem (m := m) (n := n) hg e
  unfold recEval
  exact Fine.sum _ fun t _ => h.fine_inc t hk

theorem abs_chanScore_le (j : ℕ) (ω : Record R m n) (t : ℕ) :
    |chanScore lam j ω t| ≤ |score ω t| := by
  unfold chanScore; split_ifs <;> simp

theorem abs_elemCoef_le (ω : Record R m n) (e : Elem lam) (t : ℕ) :
    |elemCoef ω e t| ≤ |score ω t| := by
  match e with
  | none => exact le_rfl
  | some z =>
    show |if t < ⌊(n : ℝ) * z.2.2⌋₊ then chanScore lam z.2.1.1 ω t else 0| ≤ _
    split_ifs
    · exact abs_chanScore_le _ _ _
    · simp

theorem chanScore_mul_score (j : ℕ) (ω : Record R m n) (t : ℕ) :
    chanScore lam j ω t * score ω t = chanScore lam j ω t ^ 2 := by
  unfold chanScore; split_ifs <;> ring

theorem chanScore_mul_of_ne {j k : Channel lam} (h : j ≠ k) (ω : Record R m n) (t : ℕ) :
    chanScore lam j.1 ω t * chanScore lam k.1 ω t = 0 := by
  by_cases hl : lam = ⊤
  · exact absurd (Subtype.ext ((j.2.2 (Or.inr hl)).trans (k.2.2 (Or.inr hl)).symm)) h
  · by_cases h1 : Sel lam j.1 (wordSum (lineSign ω) m t)
    · have h2 : ¬ Sel lam k.1 (wordSum (lineSign ω) m t) := fun h2 =>
        h (Subtype.ext ((h1.resolve_left hl).symm.trans (h2.resolve_left hl)))
      simp [chanScore, h2]
    · simp [chanScore, h1]

theorem floor_le {x : ℝ} (hx : x ≤ 1) (n : ℕ) : ⌊(n : ℝ) * x⌋₊ ≤ n :=
  (Nat.floor_le_floor (mul_le_of_le_one_right n.cast_nonneg hx)).trans (Nat.floor_natCast n).le

theorem sum_ite_lt {k n : ℕ} (h : k ≤ n) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.range n, (if t < k then f t else 0) = ∑ t ∈ Finset.range k, f t := by
  rw [← Finset.sum_filter]
  congr 1
  ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Under the fair law the sum over time of the products of the predictable factors of two
statistics converges in mean to their overlap. -/
theorem tendsto_overlap {R : ι → Set ℝ} {m n : ι → ℕ} (h : ClockRegime l m n lam) (νs : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (νs i)]
    (e e' : Elem lam) :
    Tendsto (fun i => ∫ ω, |(∑ t ∈ Finset.range (n i), elemCoef ω e t * elemCoef ω e' t) -
      overlap e e'| ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0) := by
  match e, e' with
  | none, none =>
    refine (tendsto_totalClock h νs (x := 1) (by simp)).congr fun i => ?_
    simp [elemCoef, overlap, pow_two]
  | none, some (a, j, x) =>
    refine (tendsto_chanClock h νs j x.2).congr fun i => ?_
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show |_ - _| = |_ - _|
    rw [← sum_ite_lt (floor_le x.2.2 _)]
    congr 2
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comm (elemCoef ω none t), elemCoef, elemCoef, ite_mul, zero_mul, chanScore_mul_score]
  | some (a, j, x), none =>
    refine (tendsto_chanClock h νs j x.2).congr fun i => ?_
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show |_ - _| = |_ - _|
    rw [← sum_ite_lt (floor_le x.2.2 _)]
    congr 2
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [elemCoef, elemCoef, ite_mul, zero_mul, chanScore_mul_score]
  | some (a, j, x), some (b, k, y) =>
    by_cases hjk : j = k
    · subst hjk
      refine (tendsto_chanClock h νs j (x := min x.1 y.1)
        ⟨le_min x.2.1 y.2.1, (min_le_left _ _).trans x.2.2⟩).congr fun i => ?_
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have hfl : ⌊(n i : ℝ) * min x.1 y.1⌋₊ = min ⌊(n i : ℝ) * x.1⌋₊ ⌊(n i : ℝ) * y.1⌋₊ := by
        rcases le_total x.1 y.1 with hxy | hxy
        · rw [min_eq_left hxy, min_eq_left (Nat.floor_le_floor (by gcongr))]
        · rw [min_eq_right hxy, min_eq_right (Nat.floor_le_floor (by gcongr))]
      show |_ - _| = |_ - _|
      rw [← sum_ite_lt (floor_le ((min_le_left _ _).trans x.2.2) (n i)), hfl]
      congr 1
      refine congrArg₂ _ ?_ (by simp [overlap])
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h1 : t < ⌊(n i : ℝ) * x.1⌋₊ <;> by_cases h2 : t < ⌊(n i : ℝ) * y.1⌋₊ <;>
        simp [elemCoef, h1, h2, pow_two]
    · refine tendsto_const_nhds.congr fun i => ?_
      refine ((integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
        (integral_zero (Record (R i) (m i) (n i)) ℝ (μ := fairLaw (m i) (n i) (νs i)))).symm
      have : ∀ t, elemCoef ω (some (a, j, x)) t * elemCoef ω (some (b, k, y)) t = 0 := fun t => by
        simp only [elemCoef, ite_mul, mul_ite, zero_mul, mul_zero, chanScore_mul_of_ne hjk, ite_self]
      simp [this, overlap, hjk]

/-- **Regimes with magnitude factors.** Along `l` the sizes `m, n, h` tend to infinity and
`n / 2^m → λ`. We require `0 < ρ < 1`. Each magnitude factor `g i a` is measurable and bounded.
For some fixed `C ≥ 1`, eventually `1 ≤ c`, `c⁴ ≤ √h` and all factors have absolute value at most
`C * c`. Their means tend to `ρ` for the price scores and to `√(1 - ρ²)` for the orthogonal scores.
The mean product of two factors tends to one for the same score and zero for different scores. -/
structure MagRegime (l : Filter ι) (m n : ι → ℕ) {R : ι → Set ℝ} (νs : ∀ i, Measure (R i))
    (lam : ℝ≥0∞) (ρ : ℝ) (g : ∀ i, Score → R i → ℝ) (c : ι → ℝ) : Prop
    extends ClockRegime l m n lam where
  rho_mem : 0 < ρ ∧ ρ < 1
  fine : ∀ i a, Fine (g i a)
  mean : ∀ a, Tendsto (fun i => avg (νs i) (g i a)) l (𝓝 (load (lam := lam) ρ none a))
  mean_mul : ∀ a b, Tendsto (fun i => avg (νs i) fun r => g i a r * g i b r) l
    (𝓝 (if a = b then 1 else 0))
  cut : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in l, 1 ≤ c i ∧ c i ^ 4 ≤ √(pairClock (m i) (n i)) ∧
    ∀ a r, |g i a r| ≤ C * c i

variable {R : ι → Set ℝ} {m n : ι → ℕ} {νs : ∀ i, Measure (R i)} {ρ : ℝ}
  {g : ∀ i, Score → R i → ℝ} {c : ι → ℝ}

theorem MagRegime.mono {l' : Filter ι} (h : MagRegime l m n νs lam ρ g c) (hl : l' ≤ l) :
    MagRegime l' m n νs lam ρ g c :=
  ⟨h.toClockRegime.mono hl, h.rho_mem, h.fine, fun a => (h.mean a).mono_left hl,
    fun a b => (h.mean_mul a b).mono_left hl, by
      obtain ⟨C, h1, h2⟩ := h.cut
      exact ⟨C, h1, h2.filter_mono hl⟩⟩

theorem MagRegime.rho_mem' (h : MagRegime l m n νs lam ρ g c) : 0 ≤ ρ ∧ ρ ≤ 1 :=
  ⟨h.rho_mem.1.le, h.rho_mem.2.le⟩

/-- The mean products of the magnitude factors converge. -/
theorem MagRegime.tendsto_avg_elemMag [∀ i, IsProbabilityMeasure (νs i)]
    (h : MagRegime l m n νs lam ρ g c) (e e' : Elem lam) :
    Tendsto (fun i => avg (νs i) fun r => elemMag (g i) e r * elemMag (g i) e' r) l
      (𝓝 (load ρ e .price * load ρ e' .price + load ρ e .orth * load ρ e' .orth)) := by
  have hρ := h.rho_mem
  match e, e' with
  | none, none =>
    have h2 : ρ * ρ + √(1 - ρ ^ 2) * √(1 - ρ ^ 2) = 1 := by
      rw [Real.mul_self_sqrt (by nlinarith [hρ.1, hρ.2])]; ring
    simp only [elemMag, load, h2, mul_one, avg_const]
    exact tendsto_const_nhds
  | none, some z =>
    have h1 := h.mean z.1
    simp only [elemMag, one_mul]
    refine h1.trans (le_of_eq (congrArg _ ?_))
    obtain ⟨a, z⟩ := z
    cases a <;> simp [load]
  | some z, none =>
    have h1 := h.mean z.1
    simp only [elemMag, mul_one]
    refine h1.trans (le_of_eq (congrArg _ ?_))
    obtain ⟨a, z⟩ := z
    cases a <;> simp [load]
  | some z, some z' =>
    have h1 := h.mean_mul z.1 z'.1
    simp only [elemMag]
    refine h1.trans (le_of_eq (congrArg _ ?_))
    obtain ⟨a, z⟩ := z
    obtain ⟨a', z'⟩ := z'
    cases a <;> cases a' <;> simp [load]

/-- The magnitude factors are eventually at most a constant times the height `c`. -/
theorem MagRegime.exists_bound (h : MagRegime l m n νs lam ρ g c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in l, 1 ≤ c i ∧ c i ^ 4 ≤ √(pairClock (m i) (n i)) ∧
      ∀ (e : Elem lam) (r : R i), |elemMag (g i) e r| ≤ C * c i := by
  obtain ⟨C, hC, h1⟩ := h.cut
  refine ⟨C, hC, h1.mono fun i hi => ⟨hi.1, hi.2.1, fun e r => ?_⟩⟩
  match e with
  | none =>
    simp only [elemMag, abs_one]
    nlinarith [hi.1]
  | some z => exact hi.2.2 z.1 r

end ConditionalDriftTestPower
