/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.PathDefs
public import ConditionalDriftTestPower.WienerMass

/-!
# Boxes of one kind, one channel and one time set

An integrable function on kind, channel and time vanishes almost everywhere as soon as its integrals
over all boxes with time set `(0, x]`, `0 ≤ x ≤ 1`, vanish.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Wiener

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {lam : ℝ≥0∞}

theorem isFiniteMeasure_chan (lam : ℝ≥0∞) : IsFiniteMeasure (chanMeasure lam) := by
  have := isProbabilityMeasure_clock lam
  unfold chanMeasure
  infer_instance

/-- One kind, one channel and a set of times. -/
def box (a : Score) (j : Channel lam) (T : Set ℝ) : Set (Score × Channel lam × ℝ) :=
  {z | z.1 = a ∧ z.2.1 = j ∧ z.2.2 ∈ T}

theorem box_eq (a : Score) (j : Channel lam) (T : Set ℝ) :
    box a j T = {a} ×ˢ ({j} ×ˢ T) := by
  ext z; simp [box]

theorem measurableSet_box (a : Score) (j : Channel lam) {T : Set ℝ} (hT : MeasurableSet T) :
    MeasurableSet (box a j T) := by
  rw [box_eq]
  exact (measurableSet_singleton _).prod ((measurableSet_singleton _).prod hT)

theorem chanMeasure_box (a : Score) (j : Channel lam) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) : chanMeasure lam (box a j (Set.Ioc s t)) =
      ENNReal.ofReal ((clock lam j.1 t : ℝ) - clock lam j.1 s) := by
  have := isProbabilityMeasure_clock lam
  rw [box_eq, chanMeasure, Measure.prod_prod, Measure.count_singleton, one_mul,
    clockMeasure_Ioc j hs hst ht]

theorem chanMeasure_time : ∀ᵐ z ∂chanMeasure lam, z.2.2 ∈ Set.Ioc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_clock lam
  exact Measure.quasiMeasurePreserving_snd.ae clockMeasure_time

theorem setIntegral_box_eq_zero {f : Score × Channel lam × ℝ → ℝ}
    (hf : Integrable f (chanMeasure lam)) (a : Score) (j : Channel lam)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∫ z in box a j (Set.Ioc 0 x), f z ∂chanMeasure lam = 0)
    {T : Set ℝ} (hT : MeasurableSet T) : ∫ z in box a j T, f z ∂chanMeasure lam = 0 := by
  have hu : ∫ z in box a j Set.univ, f z ∂chanMeasure lam = 0 := by
    rw [← h 1 zero_le_one le_rfl]
    refine setIntegral_congr_set ?_
    filter_upwards [chanMeasure_time (lam := lam)] with z hz
    refine propext ⟨fun h => ⟨h.1, h.2.1, hz⟩, fun h => ⟨h.1, h.2.1, trivial⟩⟩
  induction T, hT using MeasurableSpace.induction_on_inter
    ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic with
  | empty =>
    have : box a j ∅ = ∅ := by ext; simp [box]
    rw [this, setIntegral_empty]
  | basic T hT =>
    obtain ⟨x, rfl⟩ := hT
    rw [← h (max 0 (min x 1)) (le_max_left _ _) (max_le zero_le_one (min_le_right _ _))]
    refine setIntegral_congr_set ?_
    filter_upwards [chanMeasure_time (lam := lam)] with z hz
    refine propext ⟨fun h => ⟨h.1, h.2.1, hz.1, ?_⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
    · exact (le_min h.2.2 hz.2).trans (le_max_right _ _)
    · rcases le_max_iff.1 h.2.2.2 with h' | h'
      · exact absurd hz.1 (not_lt.2 h')
      · exact h'.trans (min_le_left _ _)
  | compl T hT ih =>
    have e : box a j Tᶜ = box a j Set.univ \ box a j T := by
      ext z; simp only [box, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ]
      tauto
    rw [e, setIntegral_sdiff (measurableSet_box a j hT) hf.integrableOn, hu, ih, sub_zero]
    exact fun z hz => ⟨hz.1, hz.2.1, trivial⟩
  | iUnion T hd hT ih =>
    have e : box a j (⋃ i, T i) = ⋃ i, box a j (T i) := by
      ext z; simp [box]
    rw [e, integral_iUnion (fun i => measurableSet_box a j (hT i)) ?_ hf.integrableOn]
    · simp [ih]
    · intro i k hik
      refine Set.disjoint_left.2 fun z h1 h2 => ?_
      exact Set.disjoint_left.1 (hd hik) h1.2.2 h2.2.2

theorem ae_eq_zero_of_box {f : Score × Channel lam × ℝ → ℝ} (hf : Integrable f (chanMeasure lam))
    (h : ∀ (a : Score) (j : Channel lam) (x : ℝ), 0 ≤ x → x ≤ 1 →
      ∫ z in box a j (Set.Ioc 0 x), f z ∂chanMeasure lam = 0) : f =ᵐ[chanMeasure lam] 0 := by
  refine hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  have e : s = ⋃ p : Score × Channel lam, box p.1 p.2 {x | (p.1, p.2, x) ∈ s} := by
    ext z
    simp only [Set.mem_iUnion, box, Set.mem_ofPred_eq]
    constructor
    · intro hz
      exact ⟨(z.1, z.2.1), rfl, rfl, hz⟩
    · rintro ⟨p, h1, h2, h3⟩
      rwa [← h1, ← h2] at h3
  have hm : ∀ p : Score × Channel lam, MeasurableSet {x : ℝ | (p.1, p.2, x) ∈ s} := fun p =>
    (measurable_prodMk_left.comp measurable_prodMk_left : Measurable fun x : ℝ => (p.1, p.2, x)) hs
  rw [e, integral_iUnion (fun p => measurableSet_box _ _ (hm p)) ?_ hf.integrableOn]
  · simp [fun p : Score × Channel lam => setIntegral_box_eq_zero hf p.1 p.2 (h p.1 p.2) (hm p)]
  · intro p q hpq
    refine Set.disjoint_left.2 fun z h1 h2 => hpq ?_
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.1.symm.trans h2.2.1)

theorem memLp_pair {g h : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam))
    (hh : MemLp h 2 (clockMeasure lam)) : MemLp (pairField g h) 2 (chanMeasure lam) := by
  have := isProbabilityMeasure_clock lam
  have h1 : MemLp (fun z : Score × Channel lam × ℝ => g z.2) 2 (chanMeasure lam) :=
    hg.comp_snd Measure.count
  have h2 : MemLp (fun z : Score × Channel lam × ℝ => h z.2) 2 (chanMeasure lam) :=
    hh.comp_snd Measure.count
  have m : ∀ a : Score, MeasurableSet {z : Score × Channel lam × ℝ | z.1 = a} := fun a =>
    measurable_fst (measurableSet_singleton a)
  convert (h1.indicator (m .price).nullMeasurableSet).add (h2.indicator (m .orth).nullMeasurableSet) using 1
  ext ⟨a, z⟩
  cases a <;> simp [pairField]

theorem integral_chan {F : Score × Channel lam × ℝ → ℝ} (hF : Integrable F (chanMeasure lam)) :
    ∫ z, F z ∂chanMeasure lam =
      ∫ y, F (.price, y) ∂clockMeasure lam + ∫ y, F (.orth, y) ∂clockMeasure lam := by
  have := isProbabilityMeasure_clock lam
  unfold chanMeasure at hF ⊢
  rw [integral_prod _ hF, integral_count]
  have : (Finset.univ : Finset Score) = {.price, .orth} := rfl
  rw [this, Finset.sum_pair (by simp)]

end ConditionalDriftTestPower.Wiener
