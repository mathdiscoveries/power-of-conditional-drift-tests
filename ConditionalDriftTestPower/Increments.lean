/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.RecordLaw
public import ConditionalDriftTestPower.Functional
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sums of fair signs multiplied by predictable functions of the current magnitude
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {R : Set ℝ} {m n : ℕ}

/-- The mean of a function of one magnitude. -/
noncomputable abbrev avg (ν : Measure R) (f : R → ℝ) : ℝ := ∫ r, f r ∂ν

variable (ν : Measure R) [IsProbabilityMeasure ν]

theorem avg_const (c : ℝ) : avg ν (fun _ => c) = c := by simp

theorem avg_mono {f g : R → ℝ} (hf : Fine f) (hg : Fine g) (h : ∀ r, f r ≤ g r) :
    avg ν f ≤ avg ν g := integral_mono (hf.integrable _) (hg.integrable _) h

theorem avg_le {f : R → ℝ} (hf : Fine f) {C : ℝ} (h : ∀ r, f r ≤ C) : avg ν f ≤ C :=
  (avg_mono ν hf (Fine.const C) h).trans (avg_const ν C).le

omit [IsProbabilityMeasure ν] in
theorem avg_nonneg {f : R → ℝ} (h : ∀ r, 0 ≤ f r) : 0 ≤ avg ν f := integral_nonneg h

theorem avg_add {f g : R → ℝ} (hf : Fine f) (hg : Fine g) :
    avg ν (fun r => f r + g r) = avg ν f + avg ν g :=
  integral_add (hf.integrable _) (hg.integrable _)

theorem avg_sub {f g : R → ℝ} (hf : Fine f) (hg : Fine g) :
    avg ν (fun r => f r - g r) = avg ν f - avg ν g :=
  integral_sub (hf.integrable _) (hg.integrable _)

omit [IsProbabilityMeasure ν] in
theorem avg_const_mul (c : ℝ) (f : R → ℝ) : avg ν (fun r => c * f r) = c * avg ν f :=
  integral_const_mul c f

omit [IsProbabilityMeasure ν] in
theorem abs_avg_le (f : R → ℝ) : |avg ν f| ≤ avg ν fun r => |f r| := abs_integral_le_integral_abs

/-- Jensen's inequality for the square. -/
theorem sq_avg_le {f : R → ℝ} (hf : Fine f) : avg ν f ^ 2 ≤ avg ν fun r => f r ^ 2 := by
  have h : 0 ≤ avg ν fun r => (f r - avg ν f) ^ 2 := avg_nonneg ν fun r => sq_nonneg _
  have e : (avg ν fun r => (f r - avg ν f) ^ 2) = (avg ν fun r => f r ^ 2) - avg ν f ^ 2 := by
    have : (fun r => (f r - avg ν f) ^ 2) =
        fun r => (f r ^ 2 - 2 * avg ν f * f r) + avg ν f ^ 2 := by ext r; ring
    rw [this, avg_add ν of_shape of_shape, avg_sub ν of_shape of_shape, avg_const,
      avg_const_mul]
    ring
  linarith

theorem avg_sum {ι : Type*} (s : Finset ι) {f : ι → R → ℝ} (h : ∀ i ∈ s, Fine (f i)) :
    avg ν (fun r => ∑ i ∈ s, f i r) = ∑ i ∈ s, avg ν (f i) :=
  integral_finsetSum s fun i hi => (h i hi).integrable _

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_sign {A : Type*} [MeasurableSpace A] {g : A → ℤˣ} (hg : Measurable g) :
    Fine fun a => ((g a : ℤ) : ℝ) :=
  Fine.of_factors hg fun a b h => by rw [h]

/-- The increment `S_t B_t(R_t)` at step `t`, and zero beyond the end of the record. -/
noncomputable def inc (B : ℕ → Record R m n → R → ℝ) (t : ℕ) (ω : Record R m n) : ℝ :=
  if h : t < n then (((ω.2 ⟨t, h⟩).1 : ℤ) : ℝ) * B t ω (ω.2 ⟨t, h⟩).2 else 0

/-- `B` is predictable: `B_t` depends only on what is observed before step `t` and on one more
magnitude. It is also measurable and bounded. -/
structure Predictable (B : ℕ → Record R m n → R → ℝ) : Prop where
  past : ∀ t r, PastDep t fun ω => B t ω r
  fine : ∀ t, Fine fun z : Record R m n × R => B t z.1 z.2

theorem Predictable.avg {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B) (ν : Measure R)
    (F : ℝ → ℝ) (t : ℕ) : PastDep t fun ω => avg ν fun r => F (B t ω r) := fun ω ω' h1 h2 => by
  have e : ∀ r, B t ω r = B t ω' r := fun r => hB.past t r ω ω' h1 h2
  simp only [e]

@[aesop 30% apply (transparency! := default) (rule_sets := [Measurable])]
theorem Predictable.fine_app {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B) (t : ℕ)
    {A : Type*} [MeasurableSpace A] {g : A → Record R m n} {k : A → R} (hg : Measurable g)
    (hk : Measurable k) : Fine fun a => B t (g a) (k a) :=
  (hB.fine t).app (g := fun a => (g a, k a)) (hg.prodMk hk)

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem Predictable.fine_inc {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B) (t : ℕ)
    {A : Type*} [MeasurableSpace A] {g : A → Record R m n} (hg : Measurable g) :
    Fine fun a => inc B t (g a) := by
  unfold ConditionalDriftTestPower.inc
  exact of_shape

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem Predictable.fine_inc' {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B) (t : ℕ) :
    Fine (inc B t) := hB.fine_inc t measurable_id

theorem Predictable.inc {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B) {s t : ℕ} (h : s < t) :
    PastDep t (inc B s) := by
  unfold ConditionalDriftTestPower.inc
  by_cases hs : s < n
  · simp only [hs, dite_true]
    intro ω ω' h1 h2
    have e := h2 ⟨s, hs⟩ h
    simp only [e]
    exact congrArg _ ((hB.past s _).mono h.le ω ω' h1 h2)
  · simp only [hs, dite_false]; exact PastDep.const _

theorem Predictable.fine_sum_inc {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B) (k : ℕ) :
    Fine fun ω => ∑ t ∈ Finset.range k, ConditionalDriftTestPower.inc B t ω := of_shape

theorem Predictable.sum_inc {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B) (k : ℕ) :
    PastDep k fun ω => ∑ t ∈ Finset.range k, ConditionalDriftTestPower.inc B t ω :=
  PastDep.sum fun _ ht => hB.inc (Finset.mem_range.1 ht)

theorem abs_sign (s : ℤˣ) : |((s : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or s with e | e <;> simp [e]

/-- **One step of the fair record.** Given the past, the increment is `±B_t(R_t)` with equal
chances. -/
theorem integral_inc {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B)
    {t : ℕ} (ht : t < n) {H : Record R m n → ℝ} (hH : PastDep t H) (fH : Fine H) {F : ℝ → ℝ}
    (hF : Continuous F) :
    ∫ ω, H ω * F (inc B t ω) ∂fairLaw m n ν =
      ∫ ω, H ω * avg ν (fun r => (F (B t ω r) + F (-B t ω r)) / 2) ∂fairLaw m n ν := by
  have f1 : Fine fun ω : Record R m n => (((ω.2 ⟨t, ht⟩).1 : ℤ) : ℝ) * B t ω (ω.2 ⟨t, ht⟩).2 := by
    exact of_shape
  have h := integral_step (m := m) ν ⟨t, ht⟩
    (Φ := fun ω a => H ω * F (((a.1 : ℤ) : ℝ) * B t ω a.2))
    (fun a => hH.comp₂ (hB.past t a.2) fun x y => x * F (((a.1 : ℤ) : ℝ) * y))
    ((fH.mul (f1.cont hF)).integrable _)
  simp only [inc, ht, dite_true]
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have f2 : Fine fun a : ℤˣ × R => ((a.1 : ℤ) : ℝ) * B t ω a.2 := of_shape
  show ∫ a, H ω * F (((a.1 : ℤ) : ℝ) * B t ω a.2) ∂stepLaw ν = H ω * avg ν _
  rw [integral_const_mul, integral_stepLaw ν ((f2.cont hF).integrable _)]
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_one_mul]

theorem integral_mul_inc {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B)
    (t : ℕ) {H : Record R m n → ℝ} (hH : PastDep t H) (fH : Fine H) :
    ∫ ω, H ω * inc B t ω ∂fairLaw m n ν = 0 := by
  by_cases ht : t < n
  · rw [integral_inc ν hB ht hH fH (F := fun x => x) continuous_id]
    simp
  · simp [inc, ht]

theorem integral_inc_even {B : ℕ → Record R m n → R → ℝ} (hB : Predictable B)
    {t : ℕ} (ht : t < n) {H : Record R m n → ℝ} (hH : PastDep t H) (fH : Fine H) {F : ℝ → ℝ}
    (hc : Continuous F) (hF : ∀ x, F (-x) = F x) :
    ∫ ω, H ω * F (inc B t ω) ∂fairLaw m n ν =
      ∫ ω, H ω * avg ν (fun r => F (B t ω r)) ∂fairLaw m n ν := by
  rw [integral_inc ν hB ht hH fH hc]
  simp only [hF, add_self_div_two]

/-- The second moment of a sum of increments. -/
theorem integral_sum_inc_sq {B : ℕ → Record R m n → R → ℝ}
    (hB : Predictable B) {k : ℕ} (hk : k ≤ n) :
    ∫ ω, (∑ t ∈ Finset.range k, inc B t ω) ^ 2 ∂fairLaw m n ν =
      ∑ t ∈ Finset.range k, ∫ ω, avg ν (fun r => B t ω r ^ 2) ∂fairLaw m n ν := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := hk
    have e : ∀ ω : Record R m n, (∑ t ∈ Finset.range (k + 1), inc B t ω) ^ 2 =
        ((∑ t ∈ Finset.range k, inc B t ω) ^ 2 +
          2 * ((∑ t ∈ Finset.range k, inc B t ω) * inc B k ω)) + 1 * inc B k ω ^ 2 := fun ω => by
      rw [Finset.sum_range_succ]; ring
    have h1 := integral_inc_even ν hB hkn (PastDep.const 1) (Fine.const 1) (F := fun x => x ^ 2)
      (by fun_prop) (by simp)
    simp only [e]
    rw [integral_add, integral_add, integral_const_mul,
      integral_mul_inc ν hB k (hB.sum_inc k) (hB.fine_sum_inc k), ih hkn.le,
      Finset.sum_range_succ, h1] <;> try exact of_shape
    simp

/-- The second moment of `∑ (ξ_t² - E_t ξ_t²)`, the sum of the squared increments centered at their
conditional means, is at most the sum of the fourth moments of the increments. -/
theorem integral_even_sub_sq {B : ℕ → Record R m n → R → ℝ}
    (hB : Predictable B) {k : ℕ} (hk : k ≤ n) :
    ∫ ω, (∑ t ∈ Finset.range k, (inc B t ω ^ 2 - avg ν fun r => B t ω r ^ 2)) ^ 2
        ∂fairLaw m n ν ≤
      ∑ t ∈ Finset.range k, ∫ ω, avg ν (fun r => B t ω r ^ 4) ∂fairLaw m n ν := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := hk
    set D : ℕ → Record R m n → ℝ := fun t ω => inc B t ω ^ 2 - avg ν fun r => B t ω r ^ 2 with hD
    have fD : ∀ t, Fine (D t) := fun t => by simp only [hD]; exact of_shape
    have hDp : PastDep k fun ω => ∑ t ∈ Finset.range k, D t ω :=
      PastDep.sum fun t ht => ((hB.inc (Finset.mem_range.1 ht)).comp fun x => x ^ 2).comp₂
        ((hB.avg ν (fun x => x ^ 2) t).mono (Finset.mem_range.1 ht).le) fun x y => x - y
    have hA := hB.avg ν (fun x => x ^ 2) k
    have fA : Fine fun ω => avg ν fun r => B k ω r ^ 2 := of_shape
    have c0 : ∀ {H : Record R m n → ℝ}, PastDep k H → Fine H →
        ∫ ω, H ω * inc B k ω ^ 2 ∂fairLaw m n ν =
          ∫ ω, H ω * avg ν (fun r => B k ω r ^ 2) ∂fairLaw m n ν := fun hH fH =>
      integral_inc_even ν hB hkn hH fH (F := fun x => x ^ 2) (by fun_prop) (by simp)
    have fS : Fine fun ω => ∑ t ∈ Finset.range k, D t ω := of_shape
    have c1 : ∫ ω, (∑ t ∈ Finset.range k, D t ω) * D k ω ∂fairLaw m n ν = 0 := by
      have e : ∀ ω : Record R m n, (∑ t ∈ Finset.range k, D t ω) * D k ω =
          (∑ t ∈ Finset.range k, D t ω) * inc B k ω ^ 2 -
          (∑ t ∈ Finset.range k, D t ω) * avg ν (fun r => B k ω r ^ 2) := fun ω => by
        simp only [hD]; ring
      simp only [e]
      rw [integral_sub, sub_eq_zero, c0 hDp fS] <;> try exact of_shape
    have c2 : ∫ ω, D k ω ^ 2 ∂fairLaw m n ν ≤
        ∫ ω, avg ν (fun r => B k ω r ^ 4) ∂fairLaw m n ν := by
      have e : ∀ ω : Record R m n, D k ω ^ 2 = (1 * inc B k ω ^ 4 -
          2 * ((avg ν fun r => B k ω r ^ 2) * inc B k ω ^ 2)) +
            (avg ν fun r => B k ω r ^ 2) * (avg ν fun r => B k ω r ^ 2) := fun ω => by
        simp only [hD]; ring
      have h4 := integral_inc_even ν hB hkn (PastDep.const 1) (Fine.const 1)
        (F := fun x => x ^ 4) (by fun_prop) (fun x => by ring)
      simp only [e]
      rw [integral_add, integral_sub, integral_const_mul (2 : ℝ), c0 hA fA, h4] <;> try exact of_shape
      simp only [one_mul]
      have : 0 ≤ ∫ ω, (avg ν fun r => B k ω r ^ 2) * (avg ν fun r => B k ω r ^ 2)
          ∂fairLaw m n ν := integral_nonneg fun ω => mul_self_nonneg _
      linarith
    have e : ∀ ω : Record R m n, (∑ t ∈ Finset.range (k + 1), D t ω) ^ 2 =
        ((∑ t ∈ Finset.range k, D t ω) ^ 2 +
          2 * ((∑ t ∈ Finset.range k, D t ω) * D k ω)) + D k ω ^ 2 := fun ω => by
      rw [Finset.sum_range_succ]; ring
    show ∫ ω, (∑ t ∈ Finset.range (k + 1), D t ω) ^ 2 ∂fairLaw m n ν ≤ _
    simp only [e]
    rw [integral_add, integral_add, integral_const_mul, c1, Finset.sum_range_succ] <;> try exact of_shape
    have := ih hkn.le
    change ∫ ω, (∑ t ∈ Finset.range k, D t ω) ^ 2 ∂fairLaw m n ν ≤ _ at this
    linarith

omit [IsProbabilityMeasure ν] in
/-- The sum of the fourth moments of the increments. -/
noncomputable def fourth (B : ℕ → Record R m n → R → ℝ) : ℝ :=
  ∑ t ∈ Finset.range n, ∫ ω, avg ν (fun r => B t ω r ^ 4) ∂fairLaw m n ν

omit [IsProbabilityMeasure ν] in
theorem fourth_nonneg (B : ℕ → Record R m n → R → ℝ) : 0 ≤ fourth ν B :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => avg_nonneg ν fun _ => by positivity

theorem abs_log_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)| ≤ 2 * x ^ 4 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  norm_num at h
  have h4 : |x| ^ 4 / (1 - |x|) ≤ 2 * x ^ 4 := by
    rw [div_le_iff₀ (by linarith), ← Even.pow_abs (by decide : Even 4) x]
    nlinarith [pow_nonneg (abs_nonneg x) 4]
  refine le_trans (le_of_eq ?_) (h.trans h4)
  congr 1; ring

/-- **The logarithm of a product of kernels.** For predictable `|B| ≤ 1/2` the logarithm of
`∏ (1 + ξ_t)` is `∑ ξ_t - ½ ∑ E_t ξ_t²` up to an error that is small in mean when the fourth
moments are. -/
theorem integral_log_prod_le {B : ℕ → Record R m n → R → ℝ}
    (hB : Predictable B) (hb : ∀ t ω r, |B t ω r| ≤ 1 / 2) :
    ∫ ω, |(∑ t ∈ Finset.range n, Real.log (1 + inc B t ω)) -
        ((∑ t ∈ Finset.range n, inc B t ω) -
          (∑ t ∈ Finset.range n, avg ν fun r => B t ω r ^ 2) / 2)| ∂fairLaw m n ν ≤
      √(fourth ν B) + 2 * fourth ν B := by
  have hinc : ∀ t ω, |inc B t ω| ≤ 1 / 2 := fun t ω => by
    unfold inc
    split_ifs with h
    · rw [abs_mul, abs_sign, one_mul]; exact hb _ _ _
    · norm_num
  set B3 : ℕ → Record R m n → R → ℝ := fun t ω r => B t ω r ^ 3 with hB3
  have hB3p : Predictable B3 := ⟨fun t r => (hB.past t r).comp fun x => x ^ 3,
    fun t => (hB.fine t).pow 3⟩
  have hinc3 : ∀ t ω, inc B3 t ω = inc B t ω ^ 3 := fun t ω => by
    unfold inc
    split_ifs with h
    · rcases Int.units_eq_one_or (ω.2 ⟨t, h⟩).1 with e | e <;> simp [e, hB3]; ring
    · simp
  set D : Record R m n → ℝ := fun ω =>
    ∑ t ∈ Finset.range n, (inc B t ω ^ 2 - avg ν fun r => B t ω r ^ 2)
  set C : Record R m n → ℝ := fun ω => ∑ t ∈ Finset.range n, inc B3 t ω
  have pt : ∀ ω, |(∑ t ∈ Finset.range n, Real.log (1 + inc B t ω)) -
        ((∑ t ∈ Finset.range n, inc B t ω) -
          (∑ t ∈ Finset.range n, avg ν fun r => B t ω r ^ 2) / 2)| ≤
      |D ω| / 2 + |C ω| / 3 + ∑ t ∈ Finset.range n, 2 * inc B t ω ^ 4 := fun ω => by
    have e : (∑ t ∈ Finset.range n, Real.log (1 + inc B t ω)) -
        ((∑ t ∈ Finset.range n, inc B t ω) -
          (∑ t ∈ Finset.range n, avg ν fun r => B t ω r ^ 2) / 2) =
        -(D ω / 2) + C ω / 3 + ∑ t ∈ Finset.range n, (Real.log (1 + inc B t ω) -
          (inc B t ω - inc B t ω ^ 2 / 2 + inc B t ω ^ 3 / 3)) := by
      simp only [D, C, hinc3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ => abs_log_sub_le (hinc t ω))
  have fD : Fine D := by simp only [D]; exact of_shape
  have fC : Fine C := by simp only [C]; exact of_shape
  have fL : ∀ t, Fine fun ω => Real.log (1 + inc B t ω) := fun t => by
    have h := hB.fine_inc t (g := fun ω : Record R m n => ω) measurable_id
    refine ⟨(h.1.const_add 1).log, 1, fun ω => ?_⟩
    have h1 := abs_le.1 (hinc t ω)
    refine abs_le.2 ⟨?_, ?_⟩
    · have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + inc B t ω by linarith)
      have h2 : (1 + inc B t ω)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    · have := Real.log_le_sub_one_of_pos (show 0 < 1 + inc B t ω by linarith)
      linarith
  refine (integral_mono of_shape of_shape pt).trans ?_
  rw [integral_add, integral_add, integral_div, integral_div, integral_finsetSum] <;> try exact of_shape
  have hD : ∫ ω, |D ω| ∂fairLaw m n ν ≤ √(fourth ν B) :=
    (integral_abs_le_sqrt (fD.memLp _ _)).trans
      (Real.sqrt_le_sqrt (integral_even_sub_sq ν hB le_rfl))
  have hC : ∫ ω, |C ω| ∂fairLaw m n ν ≤ √(fourth ν B) := by
    refine (integral_abs_le_sqrt (fC.memLp _ _)).trans (Real.sqrt_le_sqrt ?_)
    rw [integral_sum_inc_sq ν hB3p le_rfl]
    refine Finset.sum_le_sum fun t _ => integral_mono of_shape
      of_shape fun ω => avg_mono ν of_shape of_shape fun r => ?_
    have h1 : B t ω r ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hb t ω r, abs_nonneg (B t ω r)]
    calc (B t ω r ^ 3) ^ 2 = B t ω r ^ 4 * B t ω r ^ 2 := by ring
      _ ≤ B t ω r ^ 4 * 1 := by gcongr
      _ = _ := mul_one _
  have hQ : ∑ t ∈ Finset.range n, ∫ ω, 2 * inc B t ω ^ 4 ∂fairLaw m n ν = 2 * fourth ν B := by
    rw [fourth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [integral_const_mul]
    have := integral_inc_even ν hB (Finset.mem_range.1 ht) (PastDep.const 1) (Fine.const 1)
      (F := fun x => x ^ 4) (by fun_prop) (fun x => by ring)
    simp only [one_mul] at this
    rw [this]
  rw [hQ]
  linarith [Real.sqrt_nonneg (fourth ν B)]

theorem abs_cos_sub_le (x : ℝ) : |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 := by
  rw [abs_of_nonneg (by linarith [Real.one_sub_sq_div_two_le_cos (x := x)])]
  rcases le_total |x| 1 with h | h
  · have := (abs_le.1 (Real.cos_bound h)).2
    rw [Even.pow_abs (by decide : Even 4)] at this
    nlinarith [show 0 ≤ x ^ 4 by positivity]
  · have h2 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [Real.cos_le_one x, sq_nonneg (x ^ 2 - 1)]

theorem abs_exp_neg_sub_le {v : ℝ} (hv : 0 ≤ v) : |Real.exp (-(v / 2)) - (1 - v / 2)| ≤ v ^ 2 := by
  have h1 := Real.add_one_le_exp (-(v / 2))
  rw [abs_of_nonneg (by linarith)]
  rcases le_total v 2 with h | h
  · have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -(v / 2))
      (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith))).2
    nlinarith
  · have : Real.exp (-(v / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith

theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge h)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 := Real.add_one_le_exp (a - b)
  have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [h3]
  nlinarith [Real.exp_pos (-a), Real.exp_pos (a - b)]

/-- Under the fair law, let the increments be `S_t B_t(R_t)` with `Predictable B`. For `V ≥ 0`
and any real phase `φ`, the absolute difference between `E[cos(φ + ∑ inc)]` and
`cos φ * exp(-V / 2)` is at most twice the sum of the fourth moments of the increments plus the
mean absolute deviation of the conditional variance sum from `V`. -/
theorem abs_integral_cos_sub_le {B : ℕ → Record R m n → R → ℝ}
    (hB : Predictable B) {V : ℝ} (hV : 0 ≤ V) (φ : ℝ) :
    |∫ ω, Real.cos (φ + ∑ t ∈ Finset.range n, inc B t ω) ∂fairLaw m n ν -
        Real.cos φ * Real.exp (-(V / 2))| ≤
      2 * fourth ν B +
        ∫ ω, |(∑ t ∈ Finset.range n, avg ν fun r => B t ω r ^ 2) - V| ∂fairLaw m n ν := by
  set v : ℕ → Record R m n → ℝ := fun t ω => avg ν fun r => B t ω r ^ 2 with hv
  set A : ℕ → Record R m n → ℝ := fun k ω => ∑ t ∈ Finset.range k, v t ω with hA
  set Xi : ℕ → Record R m n → ℝ := fun k ω => ∑ t ∈ Finset.range k, inc B t ω with hξ
  have hv0 : ∀ t ω, 0 ≤ v t ω := fun t ω => avg_nonneg ν fun r => sq_nonneg _
  have hAp : ∀ k, PastDep k (A (k + 1)) := fun k => PastDep.sum fun t ht =>
    (hB.avg ν (fun x => x ^ 2) t).mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
  set w : ℕ → Record R m n → ℝ := fun k ω => Real.exp (-(max (V - A k ω) 0 / 2)) with hw
  set Z : ℕ → Record R m n → ℝ := fun k ω => Real.cos (φ + Xi k ω) * w k ω with hZ
  have fv : ∀ t, Fine (v t) := fun t => by simp only [hv]; exact of_shape
  have fA : ∀ k, Fine (A k) := fun k => by simp only [hA]; exact of_shape
  have fX : ∀ k, Fine (Xi k) := fun k => by simp only [hξ]; exact of_shape
  have fw : ∀ k, Fine (w k) := fun k => by simp only [hw]; exact of_shape
  have fZ : ∀ k, Fine (Z k) := fun k => by simp only [hZ]; exact of_shape
  have key : ∀ k ≤ n, |∫ ω, Z k ω ∂fairLaw m n ν - Real.cos φ * Real.exp (-(V / 2))| ≤
      2 * ∑ t ∈ Finset.range k, ∫ ω, avg ν (fun r => B t ω r ^ 4) ∂fairLaw m n ν +
        ∫ ω, max (A k ω - V) 0 / 2 ∂fairLaw m n ν := by
    intro k
    induction k with
    | zero =>
      intro _
      have : max (-V) 0 = 0 := max_eq_right (by linarith)
      simp [hZ, hw, hA, hξ, max_eq_left hV, this]
    | succ k ih =>
      intro hk
      have hkn : k < n := hk
      have h1 : ∫ ω, Z (k + 1) ω ∂fairLaw m n ν = ∫ ω, Real.cos (φ + Xi k ω) * w (k + 1) ω *
          avg ν (fun r => Real.cos (B k ω r)) ∂fairLaw m n ν := by
        have hH : PastDep k fun ω => Real.cos (φ + Xi k ω) * w (k + 1) ω :=
          (hB.sum_inc k).comp₂ (hAp k) fun x y =>
            Real.cos (φ + x) * Real.exp (-(max (V - y) 0 / 2))
        have hH' : PastDep k fun ω => Real.sin (φ + Xi k ω) * w (k + 1) ω :=
          (hB.sum_inc k).comp₂ (hAp k) fun x y =>
            Real.sin (φ + x) * Real.exp (-(max (V - y) 0 / 2))
        have e : ∀ ω, Z (k + 1) ω = Real.cos (φ + Xi k ω) * w (k + 1) ω * Real.cos (inc B k ω) -
            Real.sin (φ + Xi k ω) * w (k + 1) ω * Real.sin (inc B k ω) := fun ω => by
          simp only [hZ, hξ, Finset.sum_range_succ, ← add_assoc, Real.cos_add _ (inc B k ω)]
          ring
        simp only [e]
        rw [integral_sub,
          integral_inc_even ν hB hkn hH of_shape Real.continuous_cos Real.cos_neg,
          integral_inc ν hB hkn hH' of_shape Real.continuous_sin] <;> try exact of_shape
        simp [avg]
      have pt : ∀ ω, |Real.cos (φ + Xi k ω) * w (k + 1) ω * avg ν (fun r => Real.cos (B k ω r)) -
          Z k ω| ≤ 2 * avg ν (fun r => B k ω r ^ 4) +
            (max (A (k + 1) ω - V) 0 / 2 - max (A k ω - V) 0 / 2) := fun ω => by
        have hs : A (k + 1) ω = A k ω + v k ω := Finset.sum_range_succ _ _
        have c1 : |avg ν (fun r => Real.cos (B k ω r)) - Real.exp (-(v k ω / 2))| ≤
            2 * avg ν (fun r => B k ω r ^ 4) := by
          have a1 : |avg ν (fun r => Real.cos (B k ω r)) - (1 - v k ω / 2)| ≤
              avg ν (fun r => B k ω r ^ 4) := by
            have : avg ν (fun r => Real.cos (B k ω r)) - (1 - v k ω / 2) =
                avg ν fun r => Real.cos (B k ω r) - (1 - B k ω r ^ 2 / 2) := by
              have e2 : (fun r : R => 1 - B k ω r ^ 2 / 2) =
                  fun r => 1 - (1 / 2) * B k ω r ^ 2 := by ext r; ring
              rw [avg_sub, e2, avg_sub, avg_const, avg_const_mul] <;> try exact of_shape
              simp only [hv]; ring
            rw [this]
            exact (abs_avg_le ν _).trans (avg_mono ν of_shape of_shape
              fun r => abs_cos_sub_le _)
          have a2 := abs_exp_neg_sub_le (hv0 k ω)
          have a3 : v k ω ^ 2 ≤ avg ν (fun r => B k ω r ^ 4) :=
            (sq_avg_le ν of_shape).trans (le_of_eq (by congr 1; ext r; ring))
          rw [abs_sub_comm] at a2
          calc _ ≤ _ := abs_sub_le _ (1 - v k ω / 2) _
            _ ≤ _ := add_le_add a1 (a2.trans a3)
            _ = _ := by ring
        have c2 : |Real.exp (-(v k ω / 2)) * w (k + 1) ω - w k ω| ≤
            max (A (k + 1) ω - V) 0 / 2 - max (A k ω - V) 0 / 2 := by
          simp only [hw]
          rw [← Real.exp_add, ← neg_add]
          refine (abs_exp_neg_sub_exp_neg_le (by have := hv0 k ω; positivity)
            (by positivity)).trans (le_of_eq ?_)
          have p1 : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
            rcases le_total x 0 with h | h
            · rw [max_eq_right h, max_eq_left (by linarith)]; ring
            · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          have q1 := p1 (V - A (k + 1) ω)
          have q2 := p1 (V - A k ω)
          rw [neg_sub] at q1 q2
          have q3 : max (A k ω - V) 0 ≤ max (A (k + 1) ω - V) 0 :=
            max_le_max (by have := hv0 k ω; linarith) le_rfl
          rw [abs_of_nonneg] <;> linarith
        have hw1 : 0 ≤ w (k + 1) ω ∧ w (k + 1) ω ≤ 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by
            have := le_max_right (V - A (k + 1) ω) 0; linarith)⟩
        have e : Real.cos (φ + Xi k ω) * w (k + 1) ω * avg ν (fun r => Real.cos (B k ω r)) -
            Z k ω = Real.cos (φ + Xi k ω) * (w (k + 1) ω *
              (avg ν (fun r => Real.cos (B k ω r)) - Real.exp (-(v k ω / 2))) +
              (Real.exp (-(v k ω / 2)) * w (k + 1) ω - w k ω)) := by simp only [hZ]; ring
        rw [e, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
        refine (abs_add_le _ _).trans (add_le_add ?_ c2)
        rw [abs_mul, abs_of_nonneg hw1.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hw1.2).trans c1
      have h2 : |∫ ω, Z (k + 1) ω ∂fairLaw m n ν - ∫ ω, Z k ω ∂fairLaw m n ν| ≤
          2 * ∫ ω, avg ν (fun r => B k ω r ^ 4) ∂fairLaw m n ν +
            (∫ ω, max (A (k + 1) ω - V) 0 / 2 ∂fairLaw m n ν -
              ∫ ω, max (A k ω - V) 0 / 2 ∂fairLaw m n ν) := by
        rw [h1, ← integral_sub] <;> try exact of_shape
        refine abs_integral_le_integral_abs.trans ?_
        refine (integral_mono of_shape of_shape pt).trans ?_
        rw [integral_add, integral_const_mul, integral_sub] <;> try exact of_shape
      have h3 := ih hkn.le
      rw [Finset.sum_range_succ, mul_add]
      calc _ ≤ _ := abs_sub_le _ (∫ ω, Z k ω ∂fairLaw m n ν) _
        _ ≤ _ := add_le_add h2 h3
        _ = _ := by ring
  have hlast : |∫ ω, Real.cos (φ + Xi n ω) ∂fairLaw m n ν - ∫ ω, Z n ω ∂fairLaw m n ν| ≤
      ∫ ω, max (V - A n ω) 0 / 2 ∂fairLaw m n ν := by
    rw [← integral_sub] <;> try exact of_shape
    refine abs_integral_le_integral_abs.trans
      (integral_mono of_shape of_shape fun ω => ?_)
    have e : Real.cos (φ + Xi n ω) - Z n ω = Real.cos (φ + Xi n ω) * (1 - w n ω) := by
      simp only [hZ]; ring
    show |_ - _| ≤ _
    rw [e, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
    have := abs_exp_neg_sub_exp_neg_le (a := 0) (b := max (V - A n ω) 0 / 2) le_rfl (by positivity)
    rw [neg_zero, Real.exp_zero, zero_sub, abs_neg, abs_of_nonneg
      (by positivity : (0 : ℝ) ≤ max (V - A n ω) 0 / 2)] at this
    exact this
  have hsum : ∫ ω, max (V - A n ω) 0 / 2 ∂fairLaw m n ν +
      ∫ ω, max (A n ω - V) 0 / 2 ∂fairLaw m n ν ≤ ∫ ω, |A n ω - V| ∂fairLaw m n ν := by
    rw [← integral_add] <;> try exact of_shape
    refine integral_mono of_shape of_shape fun ω => ?_
    show max (V - A n ω) 0 / 2 + max (A n ω - V) 0 / 2 ≤ |A n ω - V|
    rcases le_total (A n ω) V with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have := key n le_rfl
  calc _ ≤ _ := abs_sub_le _ (∫ ω, Z n ω ∂fairLaw m n ν) _
    _ ≤ _ := add_le_add hlast this
    _ ≤ _ := by unfold fourth; linarith

end ConditionalDriftTestPower
