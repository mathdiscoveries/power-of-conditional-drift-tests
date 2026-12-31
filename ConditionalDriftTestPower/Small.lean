/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Eval

/-!
# Terms that vanish in mean and the conditional variances
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {R : ι → Set ℝ} {νs : ∀ i, Measure (R i)}
  [∀ i, IsProbabilityMeasure (νs i)]

/-- `Z` tends to zero in mean under the fair laws. Eventually it is measurable and bounded. -/
structure Small (l : Filter ι) (m n : ι → ℕ) {R : ι → Set ℝ} (νs : ∀ i, Measure (R i))
    (Z : ∀ i, Record (R i) (m i) (n i) → ℝ) : Prop where
  fine : ∀ᶠ i in l, Fine (Z i)
  lim : Tendsto (fun i => ∫ ω, |Z i ω| ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0)

namespace Small

variable {Z Z' : ∀ i, Record (R i) (m i) (n i) → ℝ}

theorem mono (h : Small l m n νs Z) (hf : ∀ᶠ i in l, Fine (Z' i)) {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ ω, |Z' i ω| ≤ C * |Z i ω|) : Small l m n νs Z' := by
  have h0 : Tendsto (fun i => C * ∫ ω, |Z i ω| ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0) := by
    simpa using h.lim.const_mul C
  refine ⟨hf, squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun ω => abs_nonneg _)
    ?_ h0⟩
  filter_upwards [hC, hf, h.fine] with i hi f1 f2
  rw [← integral_const_mul]
  exact integral_mono of_shape of_shape hi

omit [∀ i, IsProbabilityMeasure (νs i)] in
theorem mono_filter {l' : Filter ι} (h : Small l m n νs Z) (hl : l' ≤ l) : Small l' m n νs Z :=
  ⟨h.fine.filter_mono hl, h.lim.mono_left hl⟩

omit [∀ i, IsProbabilityMeasure (νs i)] in
theorem congr (h : Small l m n νs Z) (e : ∀ i ω, Z i ω = Z' i ω) : Small l m n νs Z' := by
  have : Z = Z' := funext fun i => funext fun ω => e i ω
  exact this ▸ h

omit [∀ i, IsProbabilityMeasure (νs i)] in
theorem congr' (h : Small l m n νs Z) (e : ∀ᶠ i in l, ∀ ω, Z i ω = Z' i ω) :
    Small l m n νs Z' := by
  have e' : ∀ᶠ i in l, Z i = Z' i := e.mono fun i hi => funext hi
  refine ⟨?_, h.lim.congr' ?_⟩
  · filter_upwards [h.fine, e'] with i h1 h2 using h2 ▸ h1
  · filter_upwards [e'] with i h2
    rw [h2]

theorem add (h : Small l m n νs Z) (h' : Small l m n νs Z') :
    Small l m n νs fun i ω => Z i ω + Z' i ω := by
  refine ⟨(h.fine.and h'.fine).mono fun i hi => hi.1.add hi.2, ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun ω => abs_nonneg _) ?_
    (by simpa using Tendsto.add h.lim h'.lim)
  filter_upwards [h.fine, h'.fine] with i f1 f2
  rw [← integral_add] <;> try exact of_shape
  exact integral_mono of_shape of_shape fun ω => abs_add_le _ _

omit [∀ i, IsProbabilityMeasure (νs i)] in
theorem neg (h : Small l m n νs Z) : Small l m n νs fun i ω => -Z i ω :=
  ⟨h.fine.mono fun i hi => hi.neg, by simpa only [abs_neg] using h.lim⟩

theorem sub (h : Small l m n νs Z) (h' : Small l m n νs Z') :
    Small l m n νs fun i ω => Z i ω - Z' i ω := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

omit [∀ i, IsProbabilityMeasure (νs i)] in
theorem zero : Small l m n νs fun _ _ => 0 :=
  ⟨Eventually.of_forall fun _ => Fine.const 0, by
    simp only [abs_zero, integral_zero]; exact tendsto_const_nhds⟩

theorem sum {J : Type*} (s : Finset J) {Y : J → ∀ i, Record (R i) (m i) (n i) → ℝ}
    (h : ∀ j ∈ s, Small l m n νs (Y j)) : Small l m n νs fun i ω => ∑ j ∈ s, Y j i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bdd_mul (h : Small l m n νs Z) {c : ∀ i, Record (R i) (m i) (n i) → ℝ}
    (hf : ∀ᶠ i in l, Fine (c i)) {C : ℝ}
    (hc : ∀ᶠ i in l, ∀ ω, |c i ω| ≤ C) : Small l m n νs fun i ω => c i ω * Z i ω :=
  h.mono ((hf.and h.fine).mono fun i hi => hi.1.mul hi.2) (C := C) (hc.mono fun i hi ω => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hi ω) (abs_nonneg _))

theorem const_mul (h : Small l m n νs Z) (c : ℝ) : Small l m n νs fun i ω => c * Z i ω :=
  h.bdd_mul (Eventually.of_forall fun _ => Fine.const c) (Eventually.of_forall fun _ _ => le_rfl)

theorem of_tendsto {c : ι → ℝ} (h : Tendsto c l (𝓝 0)) : Small l m n νs fun i _ => c i := by
  refine ⟨Eventually.of_forall fun i => Fine.const _, ?_⟩
  simp only [integral_const, probReal_univ, one_smul]
  simpa using h.abs

theorem of_sq (hf : ∀ᶠ i in l, Fine (Z i))
    (h : Tendsto (fun i => ∫ ω, Z i ω ^ 2 ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0)) :
    Small l m n νs Z :=
  ⟨hf, squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun ω => abs_nonneg _)
    (hf.mono fun i hi => integral_abs_le_sqrt (hi.memLp _ _))
    (by have := (Real.continuous_sqrt.tendsto 0).comp h; rwa [Real.sqrt_zero] at this)⟩

omit [∀ i, IsProbabilityMeasure (νs i)] in
/-- A nonnegative term is small when its mean tends to zero. -/
theorem of_nonneg (hf : ∀ᶠ i in l, Fine (Z i)) (h0 : ∀ᶠ i in l, ∀ ω, 0 ≤ Z i ω)
    (h : Tendsto (fun i => ∫ ω, Z i ω ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0)) :
    Small l m n νs Z :=
  ⟨hf, h.congr' (h0.mono fun _ hi => integral_congr_ae (ae_of_all _ fun ω =>
    (abs_of_nonneg (hi ω)).symm))⟩

/-- A product of two convergent factors, one of them deterministic. -/
theorem mul_tendsto {c : ι → ℝ} {a b : ℝ} (h : Small l m n νs fun i ω => Z i ω - a)
    (hc : Tendsto c l (𝓝 b)) : Small l m n νs fun i ω => Z i ω * c i - a * b := by
  have h1 : Small l m n νs fun i ω => c i * (Z i ω - a) := by
    refine h.bdd_mul (Eventually.of_forall fun i => Fine.const _) (C := |b| + 1) ?_
    filter_upwards [hc.abs.eventually_lt_const (lt_add_one |b|)] with i hi ω using hi.le
  have h2 : Small l m n νs fun i (_ : Record (R i) (m i) (n i)) => a * (c i - b) :=
    of_tendsto (by simpa using (hc.sub_const b).const_mul a)
  exact (h1.add h2).congr fun i ω => by ring

end Small

variable {lam : ℝ≥0∞} {ρ : ℝ} {g : ∀ i, Score → R i → ℝ} {c : ι → ℝ}

theorem tendsto_fourth' (h : ClockRegime l m n lam) (νs : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (νs i)] :
    Tendsto (fun i => ∑ t ∈ Finset.range (n i), ∫ ω, score ω t ^ 4 ∂fairLaw (m i) (n i) (νs i)) l
      (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun i => Finset.sum_nonneg fun t _ =>
    integral_nonneg fun ω => by positivity) ?_ (tendsto_fourth h νs)
  filter_upwards [h.clock.eventually_ge_atTop 1] with i hi
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun t _ => integral_nonneg fun ω => by positivity)
    (Real.one_le_sqrt.2 hi)

/-- Fourth moments of the scores stay negligible after multiplication by the fourth power of the
height. -/
theorem MagRegime.tendsto_fourth_cut (h : MagRegime l m n νs lam ρ g c) :
    Tendsto (fun i => c i ^ 4 * ∑ t ∈ Finset.range (n i),
      ∫ ω, score ω t ^ 4 ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := h.exists_bound
  refine squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun t _ => integral_nonneg fun ω => by positivity)) ?_
    (tendsto_fourth h.toClockRegime νs)
  filter_upwards [hC] with i hi
  exact mul_le_mul_of_nonneg_right hi.2.1
    (Finset.sum_nonneg fun t _ => integral_nonneg fun ω => by positivity)

/-- For increments of absolute value at most `K` times that of the score, the sum of the fourth
moments is at most `K⁴` times that of the scores. -/
theorem fourth_le {m n : ℕ} {R : Set ℝ} (ν : Measure R) [IsProbabilityMeasure ν]
    {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B) {K : ℝ}
    (h : ∀ t ω r, |B t ω r| ≤ K * |score ω t|) :
    fourth ν B ≤ K ^ 4 * ∑ t ∈ Finset.range n, ∫ ω, score ω t ^ 4 ∂fairLaw m n ν := by
  rw [fourth, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← integral_const_mul]
  refine integral_mono of_shape of_shape fun ω => ?_
  refine avg_le ν of_shape fun r => ?_
  rw [← Even.pow_abs (by decide : Even 4), ← Even.pow_abs (by decide : Even 4) (score ω t),
    ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h t ω r) 4

theorem MagRegime.tendsto_fourth_inc (h : MagRegime l m n νs lam ρ g c)
    {B : ∀ i, ℕ → Record (R i) (m i) (n i) → R i → ℝ} (hBp : ∀ i, Predictable (B i))
    {K : ℝ} (hB : ∀ᶠ i in l, ∀ t ω r, |B i t ω r| ≤ K * c i * |score ω t|) :
    Tendsto (fun i => fourth (νs i) (B i)) l (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun i => fourth_nonneg _ _)
    (hB.mono fun i hi => (fourth_le (νs i) (hBp i) hi).trans (le_of_eq (by rw [mul_pow, mul_assoc])))
    (by simpa using h.tendsto_fourth_cut.const_mul (K ^ 4))

theorem tendsto_score_sq (h : ClockRegime l m n lam) (νs : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (νs i)] :
    Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i), score ω t ^ 2) - 1 := by
  refine ⟨Eventually.of_forall fun i => of_shape, ?_⟩
  refine (tendsto_totalClock h νs (x := 1) (by simp)).congr fun i => ?_
  simp

/-- The total clock is eventually at most two in mean. -/
theorem eventually_sum_sq_le (h : ClockRegime l m n lam) (νs : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (νs i)] :
    ∀ᶠ i in l, ∑ t ∈ Finset.range (n i), ∫ ω, score ω t ^ 2 ∂fairLaw (m i) (n i) (νs i) ≤ 2 := by
  filter_upwards [(tendsto_score_sq h νs).lim.eventually_lt_const one_pos] with i hi
  rw [← integral_finsetSum] <;> try exact of_shape
  have : ∫ ω, ∑ t ∈ Finset.range (n i), score ω t ^ 2 ∂fairLaw (m i) (n i) (νs i) ≤
      ∫ ω, (|(∑ t ∈ Finset.range (n i), score ω t ^ 2) - 1| + 1) ∂fairLaw (m i) (n i) (νs i) :=
    integral_mono of_shape of_shape fun ω => by
      have := le_abs_self ((∑ t ∈ Finset.range (n i), score ω t ^ 2) - 1)
      show (∑ t ∈ Finset.range (n i), score ω t ^ 2) ≤ _; linarith
  rw [integral_add, integral_const, probReal_univ, one_smul] at this <;> try exact of_shape
  linarith

/-- The scores above a height are negligible in mean square when the fourth moments are small
relative to its square. -/
theorem sum_large_le {m n : ℕ} {R : Set ℝ} (ν : Measure R) [IsProbabilityMeasure ν] {δ : ℝ}
    (hδ : 0 < δ) :
    ∑ t ∈ Finset.range n, ∫ ω : Record R m n, (if |score ω t| ≤ δ then 0 else score ω t ^ 2)
      ∂fairLaw m n ν ≤
      (δ ^ 2)⁻¹ * ∑ t ∈ Finset.range n, ∫ ω, score ω t ^ 4 ∂fairLaw m n ν := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← integral_const_mul]
  refine integral_mono of_shape of_shape fun ω => ?_
  show ite _ _ _ ≤ _
  split_ifs with hs
  · positivity
  · have h1 : δ ^ 2 ≤ score ω t ^ 2 := by
      rw [← sq_abs (score ω t)]; exact pow_le_pow_left₀ hδ.le (not_le.1 hs).le 2
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (score ω t)]

/-- **Sums of variances.** Take a finite family of statistics with uniformly bounded coefficients,
which may depend on the whole record but not on the step. At each step average the square of the
combination over the magnitude `r`, with the coefficients held fixed. The mean distance of the sum
of these averages from the quadratic form of the fields tends to zero. -/
theorem MagRegime.small_variance (h : MagRegime l m n νs lam ρ g c) {J : Type*} (s : Finset J)
    (e : J → Elem lam) (a : J → ∀ i, Record (R i) (m i) (n i) → ℝ) (ha : ∀ j i, Fine (a j i))
    {C : ℝ} (hc : ∀ j ∈ s, ∀ i ω, |a j i ω| ≤ C) :
    Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i), avg (νs i) fun r =>
        (∑ j ∈ s, a j i ω * (elemCoef ω (e j) t * elemMag (g i) (e j) r)) ^ 2) -
      ∑ j ∈ s, ∑ k ∈ s, a j i ω * a k i ω *
        ∫ z, elemField ρ (e j) z * elemField ρ (e k) z ∂chanMeasure lam := by
  have fg := h.fine
  have key : ∀ j k, Small l m n νs fun i ω =>
      (∑ t ∈ Finset.range (n i), elemCoef ω (e j) t * elemCoef ω (e k) t) *
        (avg (νs i) fun r => elemMag (g i) (e j) r * elemMag (g i) (e k) r) -
      ∫ z, elemField ρ (e j) z * elemField ρ (e k) z ∂chanMeasure lam := fun j k => by
    rw [integral_elemField_mul h.rho_mem', mul_comm (_ + _)]
    exact Small.mul_tendsto ⟨Eventually.of_forall fun i => of_shape,
      tendsto_overlap h.toClockRegime νs (e j) (e k)⟩ (h.tendsto_avg_elemMag (e j) (e k))
  have hs : Small l m n νs fun i ω => ∑ j ∈ s, ∑ k ∈ s, a j i ω * a k i ω *
      ((∑ t ∈ Finset.range (n i), elemCoef ω (e j) t * elemCoef ω (e k) t) *
        (avg (νs i) fun r => elemMag (g i) (e j) r * elemMag (g i) (e k) r) -
      ∫ z, elemField ρ (e j) z * elemField ρ (e k) z ∂chanMeasure lam) := by
    refine Small.sum s fun j hj => Small.sum s fun k hk => (key j k).bdd_mul
      (Eventually.of_forall fun i => (ha j i).mul (ha k i)) (C := C * C) ?_
    refine Eventually.of_forall fun i ω => ?_
    rw [abs_mul]
    exact mul_le_mul (hc j hj i ω) (hc k hk i ω) (abs_nonneg _)
      ((abs_nonneg _).trans (hc j hj i ω))
  refine hs.congr fun i ω => ?_
  simp only [mul_sub, Finset.sum_sub_distrib]
  refine congrArg₂ _ ?_ rfl
  have fgi := fg i
  have e1 : ∀ t, (avg (νs i) fun r =>
      (∑ j ∈ s, a j i ω * (elemCoef ω (e j) t * elemMag (g i) (e j) r)) ^ 2) =
      ∑ j ∈ s, ∑ k ∈ s, a j i ω * a k i ω * (elemCoef ω (e j) t * elemCoef ω (e k) t *
        avg (νs i) fun r => elemMag (g i) (e j) r * elemMag (g i) (e k) r) := fun t => by
    simp only [pow_two, Finset.sum_mul_sum]
    rw [avg_sum _ _ fun j _ => of_shape]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [avg_sum _ _ fun j _ => of_shape]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← avg_const_mul, ← avg_const_mul]
    congr 1; ext r; ring
  simp only [e1]
  symm
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- The quadratic form of the fields as the square of their combination. -/
theorem integral_comb_sq (ρ : ℝ) {J : Type*} (s : Finset J) (e : J → Elem lam)
    (c : J → ℝ) :
    ∑ j ∈ s, ∑ k ∈ s, c j * c k *
        ∫ z, elemField ρ (e j) z * elemField ρ (e k) z ∂chanMeasure lam =
      ∫ z, (∑ j ∈ s, c j * elemField ρ (e j) z) ^ 2 ∂chanMeasure lam := by
  have hi : ∀ j k, Integrable (fun z => elemField ρ (e j) z * elemField ρ (e k) z)
      (chanMeasure lam) := fun j k => (memLp_elemField ρ (e j)).integrable_mul (memLp_elemField ρ (e k))
  simp only [pow_two, Finset.sum_mul_sum]
  have hi' : ∀ j k, Integrable (fun z => c j * elemField ρ (e j) z * (c k * elemField ρ (e k) z))
      (chanMeasure lam) := fun j k => by
    simpa only [mul_mul_mul_comm] using (hi j k).const_mul (c j * c k)
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi' j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hi' j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  congr 1; ext z; ring

end ConditionalDriftTestPower
