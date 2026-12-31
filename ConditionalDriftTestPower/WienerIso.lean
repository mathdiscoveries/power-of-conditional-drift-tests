/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.WienerTotal
public import ConditionalDriftTestPower.GaussianIsometry
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# The isometry from deterministic fields to Gaussian variables

Two families of vectors in real Hilbert spaces with equal inner products, the first of them with
dense span, are related by a linear isometry that maps the first to the second. This is applied to
the boxes `{a} × {j} × (0, x]` and the corresponding path values for `0 ≤ x ≤ 1`.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Wiener

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

section Abstract

variable {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K]

theorem norm_linearCombination {e : ι → H} {f : ι → K} (h : ∀ i j, ⟪f i, f j⟫ = ⟪e i, e j⟫)
    (c : ι →₀ ℝ) : ‖Finsupp.linearCombination ℝ f c‖ = ‖Finsupp.linearCombination ℝ e c‖ := by
  have h2 : ‖Finsupp.linearCombination ℝ f c‖ ^ 2 = ‖Finsupp.linearCombination ℝ e c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem denseRange_linearCombination [CompleteSpace H] {e : ι → H}
    (h : ∀ x : H, (∀ i, ⟪e i, x⟫ = 0) → x = 0) :
    DenseRange (Finsupp.linearCombination ℝ e) := by
  have h1 : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    exact h x fun i => (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 := Submodule.dense_iff_topologicalClosure_eq_top.2 h1
  rw [← Finsupp.range_linearCombination] at h2
  exact h2

/-- The linear isometry that maps each `e i` to `f i`, for families with equal inner products such that
only zero is orthogonal to all `e i`. -/
noncomputable def gramIsometry [CompleteSpace H] [CompleteSpace K] (e : ι → H) (f : ι → K)
    (h : ∀ i j, ⟪f i, f j⟫ = ⟪e i, e j⟫) (ht : ∀ x : H, (∀ i, ⟪e i, x⟫ = 0) → x = 0) : H →ₗᵢ[ℝ] K :=
  (Finsupp.linearCombination ℝ f).extendOfIsometry (denseRange_linearCombination ht)
    (norm_linearCombination h)

theorem gramIsometry_comb [CompleteSpace H] [CompleteSpace K] {e : ι → H} {f : ι → K}
    (h : ∀ i j, ⟪f i, f j⟫ = ⟪e i, e j⟫) (ht : ∀ x : H, (∀ i, ⟪e i, x⟫ = 0) → x = 0) (c : ι →₀ ℝ) :
    gramIsometry e f h ht (Finsupp.linearCombination ℝ e c) = Finsupp.linearCombination ℝ f c :=
  LinearMap.extendOfIsometry_eq _ (denseRange_linearCombination ht) (norm_linearCombination h) c

theorem gramIsometry_apply [CompleteSpace H] [CompleteSpace K] {e : ι → H} {f : ι → K}
    (h : ∀ i j, ⟪f i, f j⟫ = ⟪e i, e j⟫) (ht : ∀ x : H, (∀ i, ⟪e i, x⟫ = 0) → x = 0) (i : ι) :
    gramIsometry e f h ht (e i) = f i := by
  have := gramIsometry_comb h ht (Finsupp.single i 1)
  simpa using this

/-- A closed set that contains the image of every finite combination contains the whole image. -/
theorem gramIsometry_mem [CompleteSpace H] [CompleteSpace K] {e : ι → H} {f : ι → K}
    (h : ∀ i j, ⟪f i, f j⟫ = ⟪e i, e j⟫) (ht : ∀ x : H, (∀ i, ⟪e i, x⟫ = 0) → x = 0) {C : Set K}
    (hC : IsClosed C) (hc : ∀ c, Finsupp.linearCombination ℝ f c ∈ C) (x : H) :
    gramIsometry e f h ht x ∈ C := by
  refine (denseRange_linearCombination ht).induction_on (p := fun x => gramIsometry e f h ht x ∈ C) x
    (hC.preimage (gramIsometry e f h ht).continuous) fun c => ?_
  rw [gramIsometry_comb]
  exact hc c

end Abstract

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞}

/-- All kinds, channels and times in `[0, 1]`. -/
abbrev Index (lam : ℝ≥0∞) : Type := Score × Channel lam × Set.Icc (0 : ℝ) 1

theorem memLp_box (a : Score) (j : Channel lam) {T : Set ℝ} (hT : MeasurableSet T) :
    MemLp (Set.indicator (box a j T) fun _ => (1 : ℝ)) 2 (chanMeasure lam) := by
  have := isFiniteMeasure_chan lam
  exact (memLp_const 1).indicator (measurableSet_box a j hT).nullMeasurableSet

/-- The indicator of one box as an element of `L²`. -/
noncomputable def boxVec (lam : ℝ≥0∞) (i : Index lam) : Lp ℝ 2 (chanMeasure lam) :=
  (memLp_box i.1 i.2.1 (measurableSet_Ioc (a := (0 : ℝ)) (b := i.2.2))).toLp _

theorem memLp_path (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (a : Score) (j : Channel lam) (x : ℝ) :
    MemLp (S.path lam a j x) 2 S.P := S.memLp_two _ _

/-- One path value as an element of `L²`. -/
noncomputable def pathVec (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (i : Index lam) : Lp ℝ 2 S.P :=
  (memLp_path S lam i.1 i.2.1 i.2.2).toLp _

theorem integral_path (a : Score) (j : Channel lam) (x : ℝ) : ∫ ω, S.path lam a j x ω ∂S.P = 0 :=
  (S.brownian (a, j.1)).toIsPreBrownianReal.integral_eval _

theorem integral_path_mul (a b : Score) (j k : Channel lam) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, S.path lam a j x ω * S.path lam b k y ω ∂S.P =
      if a = b ∧ j = k then (clock lam j.1 (min x y) : ℝ) else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have h1 := (S.brownian (a, j.1)).toIsPreBrownianReal.covariance_eval (clock lam j.1 x)
      (clock lam j.1 y)
    rw [covariance_eq_sub (S.memLp_two _ _) (S.memLp_two _ _)] at h1
    have h2 := integral_path (S := S) a j x
    have h3 : clock lam j.1 (min x y) = min (clock lam j.1 x) (clock lam j.1 y) := by
      rcases le_total x y with h | h
      · rw [min_eq_left h, min_eq_left (clock_mono lam j.1 hx.1 h hy.2)]
      · rw [min_eq_right h, min_eq_right (clock_mono lam j.1 hy.1 h hx.2)]
    simp only [GaussianPaths.path] at h2 ⊢
    rw [h2, zero_mul, sub_zero] at h1
    rw [h3]
    simpa using h1
  · have hne : (a, j.1) ≠ (b, k.1) := fun h' =>
      h ⟨congrArg Prod.fst h', Subtype.ext (congrArg Prod.snd h')⟩
    have h1 : IndepFun (S.path lam a j x) (S.path lam b k y) S.P :=
      (S.indep.indepFun hne).comp (measurable_pi_apply (clock lam j.1 x))
        (measurable_pi_apply (clock lam k.1 y))
    have h2 := h1.integral_mul_eq_mul_integral (memLp_path S lam a j x).aestronglyMeasurable
      (memLp_path S lam b k y).aestronglyMeasurable
    rw [integral_path, zero_mul] at h2
    exact h2

theorem inner_boxVec (lam : ℝ≥0∞) (i k : Index lam) : ⟪boxVec lam i, boxVec lam k⟫ =
    if i.1 = k.1 ∧ i.2.1 = k.2.1 then (clock lam i.2.1.1 (min i.2.2 k.2.2 : ℝ) : ℝ) else 0 := by
  have := isFiniteMeasure_chan lam
  rw [boxVec, boxVec, inner_toLp_toLp]
  obtain ⟨a, j, x⟩ := i
  obtain ⟨b, l, y⟩ := k
  simp only
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have e : ∀ z, Set.indicator (box a j (Set.Ioc 0 x.1)) (fun _ => (1 : ℝ)) z *
        Set.indicator (box a j (Set.Ioc 0 y.1)) (fun _ => (1 : ℝ)) z =
        Set.indicator (box a j (Set.Ioc 0 (min x.1 y.1))) (fun _ => (1 : ℝ)) z := fun z => by
      rw [← Set.inter_indicator_mul]
      have : box a j (Set.Ioc 0 x.1) ∩ box a j (Set.Ioc 0 y.1) =
          box a j (Set.Ioc 0 (min x.1 y.1)) := by
        ext z; simp only [box, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, le_min_iff]
        tauto
      rw [this]; simp
    simp only [e]
    have hm : 0 ≤ min x.1 y.1 := le_min x.2.1 y.2.1
    rw [integral_indicator_const _ (measurableSet_box a j measurableSet_Ioc), measureReal_def,
      chanMeasure_box a j le_rfl hm ((min_le_left _ _).trans x.2.2), clock_zero]
    simp
  · refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    by_cases h1 : z ∈ box a j (Set.Ioc 0 x.1)
    · have h2 : z ∉ box b l (Set.Ioc 0 y.1) := fun h2 =>
        h ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1⟩
      simp [h2]
    · simp [h1]

theorem inner_pathVec (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (i k : Index lam) :
    ⟪pathVec S lam i, pathVec S lam k⟫ = ⟪boxVec lam i, boxVec lam k⟫ := by
  rw [inner_boxVec, pathVec, pathVec, inner_toLp_toLp, integral_path_mul _ _ _ _ i.2.2.2 k.2.2.2]

theorem boxVec_total (lam : ℝ≥0∞) (g : Lp ℝ 2 (chanMeasure lam)) (h : ∀ i, ⟪boxVec lam i, g⟫ = 0) :
    g = 0 := by
  have := isFiniteMeasure_chan lam
  refine Lp.ext ?_
  refine (ae_eq_zero_of_box ((Lp.memLp g).integrable one_le_two) fun a j x h0 h1 => ?_).trans
    (Lp.coeFn_zero ℝ 2 (chanMeasure lam)).symm
  have h2 := h (a, j, ⟨x, h0, h1⟩)
  rw [boxVec, ← Lp.toLp_coeFn g (Lp.memLp g), inner_toLp_toLp] at h2
  rw [← integral_indicator (measurableSet_box a j measurableSet_Ioc)]
  refine Eq.trans ?_ h2
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ box a j (Set.Ioc 0 x) <;> simp [hz]

/-- The linear isometry that maps the indicator of `{a} × {j} × (0, x]` to the path value at `x`
for `0 ≤ x ≤ 1`. -/
noncomputable def iso (S : GaussianPaths.{u}) (lam : ℝ≥0∞) :
    Lp ℝ 2 (chanMeasure lam) →ₗᵢ[ℝ] Lp ℝ 2 S.P :=
  gramIsometry (boxVec lam) (pathVec S lam) (inner_pathVec S lam) (boxVec_total lam)

theorem iso_boxVec (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (i : Index lam) :
    iso S lam (boxVec lam i) = pathVec S lam i := gramIsometry_apply _ _ i

/-- A Gaussian variable of mean zero has the law given by its norm. -/
theorem map_eq_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Lp ℝ 2 P} (h : HasGaussianLaw Y P) (h0 : ∫ ω, Y ω ∂P = 0) :
    P.map Y = gaussianReal 0 (‖Y‖₊ ^ 2) := by
  rw [h.map_eq_gaussianReal, h0]
  congr 1
  rw [variance_eq_integral (Lp.aestronglyMeasurable Y).aemeasurable, h0]
  have h5 := norm_sq_toLp (Lp.memLp Y)
  rw [Lp.toLp_coeFn] at h5
  simp only [sub_zero]
  rw [← h5]
  ext
  simp

theorem comb_ae (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (c : Index lam →₀ ℝ) :
    Finsupp.linearCombination ℝ (pathVec S lam) c =ᵐ[S.P]
      fun ω => ∑ i ∈ c.support, c i * S.path lam i.1 i.2.1 i.2.2 ω := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have h1 := Lp.coeFn_finsetSum c.support fun i => c i • pathVec S lam i
  have h2 : ∀ᵐ ω ∂S.P, ∀ i ∈ c.support, (c i • pathVec S lam i : Lp ℝ 2 S.P) ω =
      c i * S.path lam i.1 i.2.1 i.2.2 ω := by
    refine (ae_ball_iff c.support.countable_toSet).2 fun i _ => ?_
    filter_upwards [Lp.coeFn_smul (c i) (pathVec S lam i),
      (memLp_path S lam i.1 i.2.1 i.2.2).coeFn_toLp] with ω h3 h4
    rw [h3, Pi.smul_apply, pathVec, h4, smul_eq_mul]
  filter_upwards [h1, h2] with ω h3 h4
  rw [h3, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => h4 i hi

/-- Finite linear combinations of path values are Gaussian. -/
theorem hasGaussianLaw_comb (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (c : Index lam →₀ ℝ) :
    HasGaussianLaw (fun ω => ∑ i ∈ c.support, c i * S.path lam i.1 i.2.1 i.2.2 ω) S.P := by
  classical
  let key : Index lam → Score × ℕ := fun i => (i.1, i.2.1.1)
  let tm : Index lam → ℝ≥0 := fun i => clock lam i.2.1.1 i.2.2
  let g : (z : Score × ℕ) → (ℝ≥0 → ℝ) → ℝ := fun z w =>
    ∑ i ∈ c.support with key i = z, c i * w (tm i)
  have hg : ∀ z, Measurable (g z) := fun z => by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (measurable_pi_apply (tm i)).const_mul _
  let Y : Score × ℕ → S.Ω → ℝ := fun z ω => g z fun t => S.W z t ω
  have hY : ∀ z, HasGaussianLaw (Y z) S.P := fun z =>
    (((S.brownian z).toIsPreBrownianReal.isGaussianProcess.comp_right tm).smul c).hasGaussianLaw_fun_sum
      (I := c.support.filter fun i => key i = z)
  have hi : iIndepFun Y S.P := S.indep.comp g hg
  have hgp : IsGaussianProcess Y S.P := by
    refine ⟨fun I => ?_⟩
    have := iIndepFun.hasGaussianLaw (X := fun (z : I) => Y z.1) (fun z => hY z.1)
      (hi.precomp Subtype.val_injective)
    exact this
  refine (hgp.hasGaussianLaw_fun_sum (I := c.support.image key)).congr (ae_of_all _ fun ω => ?_)
  show ∑ z ∈ c.support.image key, ∑ i ∈ c.support with key i = z, c i * S.W z (tm i) ω =
    ∑ i ∈ c.support, c i * S.path lam i.1 i.2.1 i.2.2 ω
  rw [← Finset.sum_fiberwise_of_maps_to (s := c.support) (t := c.support.image key) (g := key)
    fun i hi => Finset.mem_image_of_mem _ hi]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.1 hi).2]
  rfl

theorem comb_law (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (c : Index lam →₀ ℝ) :
    S.P.map (Finsupp.linearCombination ℝ (pathVec S lam) c) =
      gaussianReal 0 (‖Finsupp.linearCombination ℝ (pathVec S lam) c‖₊ ^ 2) := by
  refine map_eq_of_hasGaussianLaw ((hasGaussianLaw_comb S lam c).congr (comb_ae S lam c).symm) ?_
  rw [integral_congr_ae (comb_ae S lam c), integral_finsetSum]
  · simp [integral_const_mul, integral_path]
  · exact fun i _ => ((memLp_path S lam _ _ _).integrable one_le_two).const_mul _

theorem isClosed_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsClosed {Y : Lp ℝ 2 P | P.map Y = gaussianReal 0 (‖Y‖₊ ^ 2)} :=
  IsSeqClosed.isClosed fun _ _ hX h => gaussian_law_of_tendsto_Lp hX h

/-- Every image under the isometry is a centered Gaussian variable. -/
theorem iso_law (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (g : Lp ℝ 2 (chanMeasure lam)) :
    S.P.map (iso S lam g) = gaussianReal 0 (‖g‖₊ ^ 2) := by
  have h : S.P.map (iso S lam g) = gaussianReal 0 (‖iso S lam g‖₊ ^ 2) :=
    gramIsometry_mem _ _ (isClosed_gaussian S.P) (comb_law S lam) g
  rwa [(iso S lam).nnnorm_map] at h

/-- Every image under the isometry is a function of the observed paths. -/
theorem iso_measurable (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (g : Lp ℝ 2 (chanMeasure lam)) :
    AEStronglyMeasurable[S.pathSigma lam] (iso S lam g) S.P := by
  refine gramIsometry_mem (C := {f : Lp ℝ 2 S.P | AEStronglyMeasurable[S.pathSigma lam] f S.P})
    _ _ (isClosed_aestronglyMeasurable (pathSigma_le S lam)) (fun c => ?_) g
  refine AEStronglyMeasurable.congr ?_ (comb_ae S lam c).symm
  refine (Measurable.stronglyMeasurable ?_).aestronglyMeasurable
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_path_pathSigma S lam i.1 i.2.1 i.2.2.2).const_mul _

end ConditionalDriftTestPower.Wiener
