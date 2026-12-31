/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersStep

/-!
# Step functions are dense in mean square
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {lam : ℝ≥0∞}

/-- `g` is a step function for some channels and some times in `[0, 1]`. -/
def IsStepFun (g : Channel lam × ℝ → ℝ) : Prop :=
  ∃ (J : Finset (Channel lam)) (F : Finset ℝ), (∀ x ∈ F, x ∈ Set.Icc (0 : ℝ) 1) ∧ IsStep J F g

theorem IsStepFun.common {g h : Channel lam × ℝ → ℝ} (hg : IsStepFun g) (hh : IsStepFun h)
    (F₀ : Finset ℝ) (h0 : ∀ x ∈ F₀, x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (J : Finset (Channel lam)) (F : Finset ℝ), (∀ x ∈ F, x ∈ Set.Icc (0 : ℝ) 1) ∧
      F₀ ⊆ F ∧ IsStep J F g ∧ IsStep J F h := by
  classical
  obtain ⟨J, F, hF, hg⟩ := hg
  obtain ⟨J', F', hF', hh⟩ := hh
  refine ⟨J ∪ J', F₀ ∪ (F ∪ F'), ?_, Finset.subset_union_left,
    hg.mono Finset.subset_union_left
      (Finset.subset_union_left.trans Finset.subset_union_right),
    hh.mono Finset.subset_union_right
      (Finset.subset_union_right.trans Finset.subset_union_right)⟩
  intro x hx
  simp only [Finset.mem_union] at hx
  rcases hx with hx | hx | hx
  exacts [h0 x hx, hF x hx, hF' x hx]

theorem IsStepFun.add {g h : Channel lam × ℝ → ℝ} (hg : IsStepFun g) (hh : IsStepFun h) :
    IsStepFun fun z => g z + h z := by
  obtain ⟨J, F, hF, -, h1, h2⟩ := hg.common hh ∅ (by simp)
  exact ⟨J, F, hF, h1.map₂ h2 (fun _ x y => x + y) (by simp)⟩

theorem IsStepFun.const_mul {g : Channel lam × ℝ → ℝ} (hg : IsStepFun g) (c : ℝ) :
    IsStepFun fun z => c * g z := by
  obtain ⟨J, F, hF, h1⟩ := hg
  exact ⟨J, F, hF, h1.map (fun _ x => c * x) (by simp)⟩

theorem IsStepFun.zero : IsStepFun fun _ : Channel lam × ℝ => (0 : ℝ) :=
  ⟨∅, ∅, by simp, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem IsStepFun.memLp {g : Channel lam × ℝ → ℝ} (hg : IsStepFun g) :
    MemLp g 2 (clockMeasure lam) := by
  obtain ⟨J, F, hF, h⟩ := hg
  exact h.memLp hF

theorem IsStepFun.restrict {g : Channel lam × ℝ → ℝ} (hg : IsStepFun g) {x₀ : ℝ}
    (hx : x₀ ∈ Set.Icc (0 : ℝ) 1) (B : Set (Channel lam × ℝ))
    (hB : (∀ z, z ∈ B ↔ z.2 ≤ x₀) ∨ ∀ z, z ∈ B ↔ x₀ < z.2) : IsStepFun (B.indicator g) := by
  obtain ⟨J, F, hF, h1, h2, -⟩ := hg.common hg {x₀} (by simpa using hx)
  exact ⟨J, F, hF, h2.restrict (h1 (by simp)) B hB⟩

/-- The square-integrable classes of step functions. -/
noncomputable def stepSpace (lam : ℝ≥0∞) : Submodule ℝ (Lp ℝ 2 (clockMeasure lam)) where
  carrier := {f | ∃ g, IsStepFun g ∧ f =ᵐ[clockMeasure lam] g}
  zero_mem' := ⟨_, IsStepFun.zero, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro f f' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    refine ⟨_, hg.add hg', ?_⟩
    filter_upwards [Lp.coeFn_add f f', h, h'] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  smul_mem' := by
    rintro c f ⟨g, hg, h⟩
    refine ⟨_, hg.const_mul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, h] with z h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- The measure `dA` lives on the times in `(0, 1]`. -/
theorem ae_time_mem (lam : ℝ≥0∞) : ∀ᵐ z ∂clockMeasure lam, z.2 ∈ Set.Ioc (0 : ℝ) 1 := by
  have hm : MeasurableSet {z : Channel lam × ℝ | z.2 ∈ Set.Ioc (0 : ℝ) 1} :=
    measurable_snd measurableSet_Ioc
  rw [clockMeasure, Measure.ae_sum_iff' hm]
  intro j
  rw [ae_map_iff measurable_prodMk_left.aemeasurable hm]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  show ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ∈ Set.Ioc (0 : ℝ) 1
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx0 hx
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩

/-- A function whose integral over every cell vanishes is zero almost everywhere. -/
theorem ae_eq_zero_of_cells {f : Channel lam × ℝ → ℝ} (hf : Integrable f (clockMeasure lam))
    (h : ∀ (j : Channel lam) (s t : ℝ), s < t →
      ∫ z in ({j} ×ˢ Set.Ioc s t : Set (Channel lam × ℝ)), f z ∂clockMeasure lam = 0) :
    f =ᵐ[clockMeasure lam] 0 := by
  set μ := clockMeasure lam
  let C : Set (Set (Channel lam × ℝ)) :=
    Set.image2 (· ×ˢ ·) (Set.range fun j : Channel lam => {j}) {S | ∃ l u : ℝ, l < u ∧ Set.Ioc l u = S}
  have hgen : (inferInstance : MeasurableSpace (Channel lam × ℝ)) = MeasurableSpace.generateFrom C := by
    refine (generateFrom_eq_prod ?_ ?_ ?_ ?_).symm
    · refine le_antisymm (MeasurableSpace.generateFrom_le ?_) fun s _ => ?_
      · rintro _ ⟨j, rfl⟩; exact measurableSet_singleton j
      · rw [← Set.biUnion_of_singleton s]
        exact MeasurableSet.biUnion (Set.to_countable s) fun j _ =>
          MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩
    · rw [← borel_eq_generateFrom_Ioc ℝ]; exact (BorelSpace.measurable_eq).symm
    · have : Nonempty (Channel lam) := ⟨⟨1, le_rfl, fun _ => rfl⟩⟩
      obtain ⟨e, he⟩ := exists_surjective_nat (Channel lam)
      refine ⟨fun n => {e n}, fun n => ⟨e n, rfl⟩, ?_⟩
      ext j
      obtain ⟨n, hn⟩ := he j
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact ⟨n, hn.symm⟩
    · refine ⟨fun n => Set.Ioc (-(n + 1 : ℝ)) (n + 1), fun n => ⟨_, _, ?_, rfl⟩, ?_⟩
      · have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge |x|
        have := abs_le.1 hn
        exact ⟨n, by linarith, by linarith⟩
  have hpi : IsPiSystem C := by
    refine IsPiSystem.prod ?_ (by simpa using isPiSystem_Ioc (id : ℝ → ℝ) id)
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ ⟨x, hx, hx'⟩
    simp only [Set.mem_singleton_iff] at hx hx'
    subst hx hx'
    exact ⟨x, by simp⟩
  have hall : ∀ s, MeasurableSet s → ∫ z in s, f z ∂μ = 0 := by
    have huniv : ∫ z, f z ∂μ = 0 := by
      have h1 : ∫ z, f z ∂μ = ∑' j : Channel lam,
          ∫ z in ({j} ×ˢ Set.Ioc (0 : ℝ) 1 : Set (Channel lam × ℝ)), f z ∂μ := by
        rw [← integral_iUnion]
        · refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
          filter_upwards [ae_time_mem lam] with z hz hz'
          exact absurd (Set.mem_iUnion.2 ⟨z.1, Set.mk_mem_prod rfl hz⟩) hz'
        · exact fun j => (measurableSet_singleton _).prod measurableSet_Ioc
        · intro j k hjk
          exact Set.disjoint_left.2 fun z hz hz' => hjk (by
            have h1 : z.1 = j := hz.1
            have h2 : z.1 = k := hz'.1
            rw [← h1, ← h2])
        · exact hf.integrableOn
      rw [h1]
      simp [μ, h _ 0 1 zero_lt_one]
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic s hs =>
      obtain ⟨_, ⟨j, rfl⟩, _, ⟨l, u, hlu, rfl⟩, rfl⟩ := hs
      exact h j l u hlu
    | compl s hs ih =>
      have := integral_add_compl hs hf
      rw [ih, huniv, zero_add] at this
      exact this
    | iUnion s hd hs ih =>
      rw [integral_iUnion hs hd hf.integrableOn]
      simp [ih]
  exact hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => hall s hs

theorem stepSpace_dense (lam : ℝ≥0∞) : (stepSpace lam).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal'] at hf
  have hfi : Integrable f (clockMeasure lam) := (Lp.memLp f).integrable one_le_two
  refine Lp.ext ((ae_eq_zero_of_cells hfi fun j s t hst => ?_).trans (Lp.coeFn_zero _ _ _).symm)
  have hs : IsStepFun (({j} ×ˢ Set.Ioc (max s 0) (max (max s 0) (min t 1)) :
      Set (Channel lam × ℝ)).indicator fun _ => (1 : ℝ)) := by
    by_cases h1 : max s 0 ≤ 1
    · refine ⟨_, _, ?_, isStep_cell j (le_max_right _ _) (max_le h1 (min_le_right _ _))⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨le_max_right _ _, h1⟩
      · exact ⟨(le_max_right _ _).trans (le_max_left _ _), max_le h1 (min_le_right _ _)⟩
    · rw [max_eq_left ((min_le_right _ _).trans (not_le.1 h1).le), Set.Ioc_self, Set.prod_empty,
        Set.indicator_empty]
      exact IsStepFun.zero
  have h1 := hf (hs.memLp.toLp _) ⟨_, hs, hs.memLp.coeFn_toLp⟩
  rw [L2.inner_def] at h1
  rw [← h1, ← integral_indicator ((measurableSet_singleton _).prod measurableSet_Ioc)]
  refine integral_congr_ae ?_
  filter_upwards [hs.memLp.coeFn_toLp, ae_time_mem lam] with z h2 h3
  rw [h2]
  have h4 : z ∈ ({j} ×ˢ Set.Ioc s t : Set (Channel lam × ℝ)) ↔
      z ∈ ({j} ×ˢ Set.Ioc (max s 0) (max (max s 0) (min t 1)) : Set (Channel lam × ℝ)) := by
    simp only [Set.mem_prod, Set.mem_Ioc, max_lt_iff, le_max_iff, le_min_iff]
    refine and_congr_right fun _ => ⟨fun h => ⟨⟨h.1, h3.1⟩, Or.inr ⟨h.2, h3.2⟩⟩, fun h => ⟨h.1.1, ?_⟩⟩
    rcases h.2 with h5 | h5
    · rcases h5 with h5 | h5
      · exact absurd h.1.1 (not_lt.2 h5)
      · exact absurd h.1.2 (not_lt.2 h5)
    · exact h5.1
  by_cases h5 : z ∈ ({j} ×ˢ Set.Ioc s t : Set (Channel lam × ℝ))
  · rw [Set.indicator_of_mem h5, Set.indicator_of_mem (h4.1 h5)]; simp
  · rw [Set.indicator_of_notMem h5, Set.indicator_of_notMem fun h => h5 (h4.2 h)]; simp

/-- Every square-integrable function is close in mean square to a step function. -/
theorem exists_step_near {g : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam)) {ε : ℝ}
    (hε : 0 < ε) : ∃ f, IsStepFun f ∧
      eLpNorm (fun z => f z - g z) 2 (clockMeasure lam) ≤ ENNReal.ofReal ε := by
  have h1 : hg.toLp g ∈ closure (stepSpace lam : Set (Lp ℝ 2 (clockMeasure lam))) := by
    rw [← Submodule.topologicalClosure_coe, stepSpace_dense]; trivial
  obtain ⟨f', ⟨f, hf, hff⟩, hd⟩ := Metric.mem_closure_iff.1 h1 ε hε
  refine ⟨f, hf, ?_⟩
  rw [dist_comm, Lp.dist_def] at hd
  have h2 : eLpNorm (fun z => f z - g z) 2 (clockMeasure lam) =
      eLpNorm (⇑f' - ⇑(hg.toLp g)) 2 (clockMeasure lam) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hff, hg.coeFn_toLp] with z h3 h4
    rw [Pi.sub_apply, h3, h4]
  rw [h2]
  refine (ENNReal.le_ofReal_iff_toReal_le ?_ hε.le).2 hd.le
  exact ((Lp.memLp f').sub (Lp.memLp _)).eLpNorm_ne_top

end ConditionalDriftTestPower.Filters
