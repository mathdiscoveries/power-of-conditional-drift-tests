/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Measurability
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Bounded measurable functions

The set of magnitudes may be infinite, and then so is the space of records, so integrability has to
be checked. Almost all functions that occur are measurable and bounded. The lemmas below that carry
the attribute `aesop` are rules in the rule set of the tactic `measurability`, and `of_shape` uses
this rule set.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory

/-- A real function that is measurable and bounded. -/
def Fine {A : Type*} [MeasurableSpace A] (f : A → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ a, |f a| ≤ C

namespace Fine

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {f g : A → ℝ}

@[aesop safe 0 apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem const (c : ℝ) : Fine fun _ : A => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem add (hf : Fine f) (hg : Fine g) : Fine fun a => f a + g a := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun a => (abs_add_le _ _).trans (add_le_add (hC a) (hD a))⟩

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem neg (hf : Fine f) : Fine fun a => -f a := by
  obtain ⟨hf, C, hC⟩ := hf
  exact ⟨hf.neg, C, fun a => by rw [abs_neg]; exact hC a⟩

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem sub (hf : Fine f) (hg : Fine g) : Fine fun a => f a - g a := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem mul (hf : Fine f) (hg : Fine g) : Fine fun a => f a * g a := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, fun a => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC a) (hD a) (abs_nonneg _) ((abs_nonneg _).trans (hC a))

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem div_const (hf : Fine f) (c : ℝ) : Fine fun a => f a / c := by
  simp only [div_eq_mul_inv]; exact hf.mul (const _)

/-- A continuous function of a bounded measurable function. -/
theorem cont (hf : Fine f) {F : ℝ → ℝ} (hF : Continuous F) : Fine fun a => F (f a) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨hF.measurable.comp hf, D, fun a => hD _ (abs_le.1 (hC a))⟩

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem pow (hf : Fine f) (k : ℕ) : Fine fun a => f a ^ k :=
  hf.cont (F := fun x => x ^ k) (by fun_prop)

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem abs (hf : Fine f) : Fine fun a => |f a| := hf.cont continuous_abs

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem exp (hf : Fine f) : Fine fun a => Real.exp (f a) := hf.cont Real.continuous_exp

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem cos (hf : Fine f) : Fine fun a => Real.cos (f a) := hf.cont Real.continuous_cos

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem sin (hf : Fine f) : Fine fun a => Real.sin (f a) := hf.cont Real.continuous_sin

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem sqrt (hf : Fine f) : Fine fun a => √(f a) := hf.cont Real.continuous_sqrt

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem max (hf : Fine f) (hg : Fine g) : Fine fun a => max (f a) (g a) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.max hg, Max.max C D, fun a => abs_max_le_max_abs_abs.trans (max_le_max (hC a) (hD a))⟩

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem min (hf : Fine f) (hg : Fine g) : Fine fun a => min (f a) (g a) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.min hg, Max.max C D, fun a => abs_min_le_max_abs_abs.trans (max_le_max (hC a) (hD a))⟩

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem sum {J : Type*} (s : Finset J) {f : J → A → ℝ} (h : ∀ j ∈ s, Fine (f j)) :
    Fine fun a => ∑ j ∈ s, f j a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem prod {J : Type*} (s : Finset J) {f : J → A → ℝ} (h : ∀ j ∈ s, Fine (f j)) :
    Fine fun a => ∏ j ∈ s, f j a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ite {p : A → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a}) (hf : Fine f)
    (hg : Fine g) : Fine fun a => if p a then f a else g a := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨Measurable.ite hp hf hg, Max.max C D, fun a => ?_⟩
  show |if p a then f a else g a| ≤ _
  split_ifs
  · exact (hC a).trans (le_max_left _ _)
  · exact (hD a).trans (le_max_right _ _)

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem ite_const {p : Prop} [Decidable p] (hf : p → Fine f) (hg : ¬ p → Fine g) :
    Fine fun a => if p then f a else g a := by
  split_ifs with h
  · exact hf h
  · exact hg h

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem dite_const {p : Prop} [Decidable p] {f : p → A → ℝ} {g : ¬ p → A → ℝ}
    (hf : ∀ h, Fine (f h)) (hg : ∀ h, Fine (g h)) :
    Fine fun a => if h : p then f h a else g h a := by
  split_ifs with h
  · exact hf h
  · exact hg h

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem ite_le {F G : A → ℝ} (hF : Fine F) (hG : Fine G) (hf : Fine f) (hg : Fine g) :
    Fine fun a => if F a ≤ G a then f a else g a :=
  ite (measurableSet_le hF.1 hG.1) hf hg

@[aesop 10% apply (rule_sets := [Measurable])]
theorem app {f : B → ℝ} (hf : Fine f) {g : A → B} (hg : Measurable g) : Fine fun a => f (g a) := by
  obtain ⟨hf, C, hC⟩ := hf
  exact ⟨hf.comp hg, C, fun a => hC _⟩

/-- A function that is determined by a measurable map into a finite space. -/
theorem of_factors {D : Type*} [MeasurableSpace D] [Finite D] [MeasurableSingletonClass D]
    {q : A → D} (hq : Measurable q) (h : ∀ a b, q a = q b → f a = f b) : Fine f := by
  have e : f = Function.extend q f 0 ∘ q := by
    ext a
    exact (Function.FactorsThrough.extend_apply (f := q) (g := f) (fun a b e => h a b e) 0 a).symm
  have h2 : ∃ C, ∀ d, |Function.extend q f 0 d| ≤ C := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun d => |Function.extend q f 0 d|).bddAbove
    exact ⟨C, fun d => hC ⟨d, rfl⟩⟩
  obtain ⟨C, hC⟩ := h2
  refine ⟨?_, C, fun a => ?_⟩
  · rw [e]; exact Measurable.of_discrete.comp hq
  · rw [e]; exact hC _

theorem of_abs_le (hf : Measurable f) (hg : Fine g) (h : ∀ a, |f a| ≤ |g a|) : Fine f := by
  obtain ⟨-, C, hC⟩ := hg
  exact ⟨hf, C, fun a => (h a).trans (hC a)⟩

@[aesop 50% apply (rule_sets := [Measurable])]
theorem integrable (hf : Fine f) (μ : Measure A) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hf, C, hC⟩ := hf
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

theorem memLp (hf : Fine f) (μ : Measure A) [IsFiniteMeasure μ] (p : ENNReal) : MemLp f p μ := by
  obtain ⟨hf, C, hC⟩ := hf
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem integral {F : A → B → ℝ} (hF : Fine fun z : A × B => F z.1 z.2) (ν : Measure B)
    [IsProbabilityMeasure ν] : Fine fun a => ∫ b, F a b ∂ν := by
  obtain ⟨hF, C, hC⟩ := hF
  refine ⟨(hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable, C, fun a => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun b => F a b) (C := C)
    (ae_of_all _ fun b => hC (a, b))
  simpa using h

end Fine

/-- Shows by the shape of a function that it is measurable and bounded, or integrable for this
reason. -/
theorem of_shape {p : Prop} (h : p := by
    aesop (config := { enableSimp := false, terminal := true }) (rule_sets := [Measurable])) : p :=
  h

example {A : Type*} [MeasurableSpace A] {f g : A → ℝ} (hf : Fine f) (hg : Fine g) :
    Fine fun z : A × A => |f z.1 * g z.2 - 3| ^ 2 / 2 := of_shape

example {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] {f g : A → ℝ}
    (hf : Fine f) (hg : Fine g) : ∫ a, (f a + g a) ∂μ = ∫ a, f a ∂μ + ∫ a, g a ∂μ := by
  rw [integral_add] <;> exact of_shape

end ConditionalDriftTestPower
