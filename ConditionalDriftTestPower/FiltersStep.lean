/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Wiener

/-!
# Deterministic step functions of channel and time

A step function has finite channel support, vanishes off `(0, 1]`, and is constant between finitely
many times. On a grid through these times it is a finite linear combination of cell indicators,
weighted by the values at the right endpoints.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞}

/-- `g` vanishes off the channels of `J` and off `(0, 1]`, and it is constant on every interval
`(x, y]` that no time of `F` cuts. -/
def IsStep (J : Finset (Channel lam)) (F : Finset ℝ) (g : Channel lam × ℝ → ℝ) : Prop :=
  (∀ j x, j ∉ J → g (j, x) = 0) ∧ (∀ j x, x ∉ Set.Ioc (0 : ℝ) 1 → g (j, x) = 0) ∧
    ∀ j x y, x ≤ y → (∀ a ∈ F, a < x ∨ y ≤ a) → g (j, x) = g (j, y)

theorem IsStep.mono {J J' : Finset (Channel lam)} {F F' : Finset ℝ} {g : Channel lam × ℝ → ℝ}
    (h : IsStep J F g) (hJ : J ⊆ J') (hF : F ⊆ F') : IsStep J' F' g :=
  ⟨fun j x hj => h.1 j x fun h' => hj (hJ h'), h.2.1,
    fun j x y hxy ha => h.2.2 j x y hxy fun a haF => ha a (hF haF)⟩

/-- A pointwise function of two step functions that vanishes where both vanish is a step
function. It may depend on the channel. -/
theorem IsStep.map₂ {J : Finset (Channel lam)} {F : Finset ℝ} {g h : Channel lam × ℝ → ℝ}
    (hg : IsStep J F g) (hh : IsStep J F h) (φ : Channel lam → ℝ → ℝ → ℝ) (h0 : ∀ j, φ j 0 0 = 0) :
    IsStep J F fun z => φ z.1 (g z) (h z) := by
  refine ⟨fun j x hj => ?_, fun j x hx => ?_, fun j x y hxy ha => ?_⟩
  · simp only [hg.1 j x hj, hh.1 j x hj, h0]
  · simp only [hg.2.1 j x hx, hh.2.1 j x hx, h0]
  · simp only [hg.2.2 j x y hxy ha, hh.2.2 j x y hxy ha]

theorem IsStep.map {J : Finset (Channel lam)} {F : Finset ℝ} {g : Channel lam × ℝ → ℝ}
    (hg : IsStep J F g) (φ : Channel lam → ℝ → ℝ) (h0 : ∀ j, φ j 0 = 0) :
    IsStep J F fun z => φ z.1 (g z) := hg.map₂ hg (fun j x _ => φ j x) h0

/-- Restriction to the times up to `x₀`, or after `x₀`. -/
theorem IsStep.restrict {J : Finset (Channel lam)} {F : Finset ℝ} {g : Channel lam × ℝ → ℝ}
    (hg : IsStep J F g) {x₀ : ℝ} (hx : x₀ ∈ F) (B : Set (Channel lam × ℝ))
    (hB : (∀ z, z ∈ B ↔ z.2 ≤ x₀) ∨ ∀ z, z ∈ B ↔ x₀ < z.2) : IsStep J F (B.indicator g) := by
  refine ⟨fun j x hj => ?_, fun j x hx => ?_, fun j x y hxy ha => ?_⟩
  · exact Set.indicator_apply_eq_zero.2 fun _ => hg.1 j x hj
  · exact Set.indicator_apply_eq_zero.2 fun _ => hg.2.1 j x hx
  · have h1 : (j, x) ∈ B ↔ (j, y) ∈ B := by
      rcases hB with hB | hB
      · rw [hB, hB]
        exact ⟨fun h => (ha x₀ hx).resolve_left (not_lt.2 h), fun h => hxy.trans h⟩
      · rw [hB, hB]
        exact ⟨fun h => h.trans_le hxy, fun h => (ha x₀ hx).resolve_right (not_le.2 h)⟩
    by_cases h : (j, x) ∈ B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h1.1 h), hg.2.2 j x y hxy ha]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (h1.2 h')]

/-- The indicator of one channel and one interval in `[0, 1]`. -/
theorem isStep_cell (j : Channel lam) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) :
    IsStep {j} {s, t} (({j} ×ˢ Set.Ioc s t : Set (Channel lam × ℝ)).indicator fun _ => (1 : ℝ)) := by
  refine ⟨fun k x hk => ?_, fun k x hx => ?_, fun k x y hxy ha => ?_⟩
  · refine Set.indicator_of_notMem (fun h => hk ?_) _
    simpa using h.1
  · refine Set.indicator_of_notMem (fun h => hx ?_) _
    exact ⟨hs.trans_lt h.2.1, h.2.2.trans ht⟩
  · have h1 := ha s (by simp)
    have h2 := ha t (by simp)
    have h3 : (k, x) ∈ ({j} ×ˢ Set.Ioc s t : Set (Channel lam × ℝ)) ↔
        (k, y) ∈ ({j} ×ˢ Set.Ioc s t : Set (Channel lam × ℝ)) := by
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨h, h4, h5⟩
        exact ⟨h, h4.trans_le hxy, h2.resolve_left (not_lt.2 h5)⟩
      · rintro ⟨h, h4, h5⟩
        exact ⟨h, h1.resolve_right (not_le.2 h4), hxy.trans h5⟩
    simp only [Set.indicator_apply, h3]

/-- A function of the channel alone, cut off to finitely many channels, is a step function. -/
theorem isStep_const (J : Finset (Channel lam)) (a : Channel lam → ℝ) :
    IsStep J {0, 1} ({z | z.1 ∈ J ∧ z.2 ∈ Set.Ioc (0 : ℝ) 1}.indicator fun z => a z.1) := by
  refine ⟨fun j x hj => Set.indicator_of_notMem (fun h => hj h.1) _,
    fun j x hx => Set.indicator_of_notMem (fun h => hx h.2) _, fun j x y hxy ha => ?_⟩
  have h0 := ha 0 (by simp)
  have h1 := ha 1 (by simp)
  have h : x ∈ Set.Ioc (0 : ℝ) 1 ↔ y ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨fun h => ⟨h.1.trans_le hxy, h1.resolve_left (not_lt.2 h.2)⟩,
      fun h => ⟨h0.resolve_right (not_le.2 h.1), hxy.trans h.2⟩⟩
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, h]

/-- Every time of `F` is a time of the grid. -/
def Adapted (p : Grid) (F : Finset ℝ) : Prop := ∀ a ∈ F, ∃ i, p.time i = a

theorem exists_grid (F : Finset ℝ) (hF : ∀ x ∈ F, x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : Grid, Adapted p F := by
  classical
  set G : Finset ℝ := insert 0 (insert 1 F) with hG
  have h0 : (0 : ℝ) ∈ G := by simp [hG]
  have h1 : (1 : ℝ) ∈ G := by simp [hG]
  have hI : ∀ x ∈ G, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [hG, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · simp
    · simp
    · exact hF x hx
  have hc : G.card = (G.card - 1) + 1 := by
    have := Finset.card_pos.2 ⟨0, h0⟩
    omega
  let e := G.orderEmbOfFin hc
  have hr : ∀ x ∈ G, ∃ i, e i = x := fun x hx => by
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  refine ⟨⟨G.card - 1, e, ?_, ?_, e.strictMono⟩, fun a ha => hr a (by simp [hG, ha])⟩
  · obtain ⟨i, hi⟩ := hr 0 h0
    refine le_antisymm ?_ (hI _ (G.orderEmbOfFin_mem hc _)).1
    rw [← hi]
    exact e.monotone (Fin.zero_le i)
  · obtain ⟨i, hi⟩ := hr 1 h1
    refine le_antisymm (hI _ (G.orderEmbOfFin_mem hc _)).2 ?_
    rw [← hi]
    exact e.monotone (Fin.le_last i)

theorem time_mem (p : Grid) (i : Fin (p.size + 1)) : p.time i ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [← p.time_zero]; exact p.time_strictMono.monotone (Fin.zero_le i)
  · rw [← p.time_last]; exact p.time_strictMono.monotone (Fin.le_last i)

theorem time_lt (p : Grid) (i : Fin p.size) : p.time i.castSucc < p.time i.succ :=
  p.time_strictMono Fin.castSucc_lt_succ

/-- The cell of the grid that contains `x`. -/
theorem exists_cell (p : Grid) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ i : Fin p.size, x ∈ Set.Ioc (p.time i.castSucc) (p.time i.succ) := by
  have h : ∀ k : Fin (p.size + 1), x ≤ p.time k →
      ∃ i : Fin p.size, x ∈ Set.Ioc (p.time i.castSucc) (p.time i.succ) := by
    intro k
    induction k using Fin.induction with
    | zero => intro h; rw [p.time_zero] at h; exact absurd hx.1 (not_lt.2 h)
    | succ i ih =>
      intro h
      by_cases h' : x ≤ p.time i.castSucc
      · exact ih h'
      · exact ⟨i, not_le.1 h', h⟩
  exact h (Fin.last _) (by rw [p.time_last]; exact hx.2)

theorem cell_unique (p : Grid) {x : ℝ} {i k : Fin p.size}
    (hi : x ∈ Set.Ioc (p.time i.castSucc) (p.time i.succ))
    (hk : x ∈ Set.Ioc (p.time k.castSucc) (p.time k.succ)) : i = k := by
  have h1 := p.time_strictMono.lt_iff_lt.1 (hi.1.trans_le hk.2)
  have h2 := p.time_strictMono.lt_iff_lt.1 (hk.1.trans_le hi.2)
  rw [Fin.lt_def] at h1 h2
  simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
  exact Fin.ext (by omega)

/-- On a cell of an adapted grid a step function has its value at the right end. -/
theorem IsStep.eq_of_mem {J : Finset (Channel lam)} {F : Finset ℝ} {g : Channel lam × ℝ → ℝ}
    (hg : IsStep J F g) {p : Grid} (hp : Adapted p F) {i : Fin p.size} {x : ℝ}
    (hx : x ∈ Set.Ioc (p.time i.castSucc) (p.time i.succ)) (j : Channel lam) :
    g (j, x) = g (j, p.time i.succ) := by
  refine hg.2.2 j x _ hx.2 fun a ha => ?_
  obtain ⟨k, rfl⟩ := hp a ha
  rcases le_or_gt k i.castSucc with h | h
  · exact Or.inl ((p.time_strictMono.monotone h).trans_lt hx.1)
  · exact Or.inr (p.time_strictMono.monotone (Fin.castSucc_lt_iff_succ_le.1 h))

/-- The cell of channel `j` with index `i`. -/
def cell (p : Grid) (i : Fin p.size) (j : Channel lam) : Set (Channel lam × ℝ) :=
  {j} ×ˢ Set.Ioc (p.time i.castSucc) (p.time i.succ)

theorem measurableSet_cell (p : Grid) (i : Fin p.size) (j : Channel lam) :
    MeasurableSet (cell p i j) := (measurableSet_singleton _).prod measurableSet_Ioc

/-- On an adapted grid, a step function is the sum of each cell indicator multiplied by the value
on that channel at the right endpoint. -/
theorem IsStep.eq_sum {J : Finset (Channel lam)} {F : Finset ℝ} {g : Channel lam × ℝ → ℝ}
    (hg : IsStep J F g) {p : Grid} (hp : Adapted p F) (z : Channel lam × ℝ) :
    g z = ∑ i : Fin p.size, ∑ j ∈ J,
      (cell p i j).indicator (fun _ => g (j, p.time i.succ)) z := by
  obtain ⟨k, x⟩ := z
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · obtain ⟨i, hi⟩ := exists_cell p hx
    rw [Finset.sum_eq_single i]
    · by_cases hk : k ∈ J
      · rw [Finset.sum_eq_single k, Set.indicator_of_mem, hg.eq_of_mem hp hi]
        · exact ⟨rfl, hi⟩
        · intro j _ hj
          exact Set.indicator_of_notMem (fun h => hj (by simpa using h.1.symm)) _
        · exact fun h => absurd hk h
      · rw [hg.1 k x hk]
        refine (Finset.sum_eq_zero fun j hj => ?_).symm
        refine Set.indicator_of_notMem (fun h => hk ?_) _
        have : k = j := by simpa using h.1
        rwa [this]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j _ => ?_
      exact Set.indicator_of_notMem (fun h => hi' (cell_unique p h.2 hi)) _
    · simp
  · rw [hg.2.1 k x hx]
    refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).symm
    refine Set.indicator_of_notMem (fun h => hx ?_) _
    exact ⟨(time_mem p _).1.trans_lt h.2.1, h.2.2.trans (time_mem p _).2⟩

/-- The mass of a cell is the increment of the clock. -/
theorem clockMeasure_real_cell (p : Grid) (i : Fin p.size) (j : Channel lam) :
    (clockMeasure lam).real (cell p i j) = p.mass lam i j := by
  have h0 := (time_mem p i.castSucc)
  have h1 := (time_mem p i.succ)
  have h01 := (time_lt p i).le
  have hsub : Set.Ioc (p.time i.castSucc) (p.time i.succ) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun x hx => ⟨h0.1.trans hx.1.le, hx.2.trans h1.2⟩
  have hm := measurableSet_cell p i j
  have e : clockMeasure lam (cell p i j) =
      ∫⁻ x in Set.Ioc (p.time i.castSucc) (p.time i.succ), ENNReal.ofReal (clockDensity lam j x) := by
    rw [clockMeasure, Measure.sum_apply _ hm, tsum_eq_single j]
    · rw [Measure.map_apply measurable_prodMk_left hm]
      have e : Prod.mk j ⁻¹' (cell p i j) = Set.Ioc (p.time i.castSucc) (p.time i.succ) := by
        ext x; simp [cell]
      rw [e, withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.2 hsub]
    · intro k hk
      rw [Measure.map_apply measurable_prodMk_left hm]
      have e : Prod.mk k ⁻¹' (cell p i j) = ∅ := by
        ext x; simp [cell, hk]
      rw [e, measure_empty]
  rw [measureReal_def, e, Grid.mass, clock_sub lam j h0.1 h01 h1.2,
    intervalIntegral.integral_of_le h01, integral_eq_lintegral_of_nonneg_ae]
  · exact (ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun x hx => clockDensity_nonneg lam j (hsub hx).1)
  · exact (measurable_clockDensity lam j).aestronglyMeasurable

theorem IsStep.integrable {J : Finset (Channel lam)} {F : Finset ℝ} {g : Channel lam × ℝ → ℝ}
    (hg : IsStep J F g) (hF : ∀ x ∈ F, x ∈ Set.Icc (0 : ℝ) 1) : Integrable g (clockMeasure lam) := by
  obtain ⟨p, hp⟩ := exists_grid F hF
  rw [funext (hg.eq_sum hp)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_const _).indicator (measurableSet_cell p i j)

theorem IsStep.memLp {J : Finset (Channel lam)} {F : Finset ℝ} {g : Channel lam × ℝ → ℝ}
    (hg : IsStep J F g) (hF : ∀ x ∈ F, x ∈ Set.Icc (0 : ℝ) 1) : MemLp g 2 (clockMeasure lam) := by
  refine (memLp_two_iff_integrable_sq (hg.integrable hF).aestronglyMeasurable).2 ?_
  exact (hg.map (fun _ x => x ^ 2) (by simp)).integrable hF

/-- The integral of a step function is a finite sum over the cells of an adapted grid. -/
theorem IsStep.integral_eq {J : Finset (Channel lam)} {F : Finset ℝ} {g : Channel lam × ℝ → ℝ}
    (hg : IsStep J F g) {p : Grid} (hp : Adapted p F) :
    ∫ z, g z ∂clockMeasure lam = ∑ i : Fin p.size, ∑ j ∈ J, g (j, p.time i.succ) * p.mass lam i j := by
  have hi : ∀ i j, Integrable ((cell p i j).indicator fun _ => g (j, p.time i.succ))
      (clockMeasure lam) := fun i j => (integrable_const _).indicator (measurableSet_cell p i j)
  rw [integral_congr_ae (ae_of_all _ (hg.eq_sum hp)),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ (measurableSet_cell p i j), clockMeasure_real_cell, smul_eq_mul,
    mul_comm]

end ConditionalDriftTestPower.Filters
