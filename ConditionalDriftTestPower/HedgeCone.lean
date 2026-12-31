/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.HedgeFields
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The cone of trading gains after costs
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory ProbabilityTheory Filter Topology StepDensity
open scoped ENNReal NNReal RealInnerProductSpace

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {p : Grid}

/-- The gain of a simple field after the proportional costs. -/
noncomputable def gain (ζ : ℝ) (g : SimpleField S lam) (ω : S.Ω) : ℝ :=
  g.integral .price ω - g.cost ζ ω

theorem cylinder_mono {s t : ℝ} (h : s ≤ t) {f : S.Ω → ℝ} (hf : S.IsPastCylinder lam s f) :
    S.IsPastCylinder lam t f := by
  obtain ⟨N, a, j, x, F, hx, hf⟩ := hf
  exact ⟨N, a, j, x, F, fun i => ⟨(hx i).1, (hx i).2.trans h⟩, hf⟩

open Classical in
/-- The coefficients of a simple field on a finer grid, zero outside its support. -/
noncomputable def rc (g : SimpleField S lam) (h : Refines p (gridOf g)) (l : Fin p.size)
    (j : Channel lam) (ω : S.Ω) : ℝ :=
  if j ∈ g.supp then g.coeff (index h l) j ω else 0

theorem rc_cylinder (g : SimpleField S lam) (h : Refines p (gridOf g)) (l : Fin p.size)
    (j : Channel lam) : S.IsPastCylinder lam (p.time l.castSucc) (rc g h l j) := by
  by_cases hj : j ∈ g.supp
  · have : rc g h l j = g.coeff (index h l) j := funext fun ω => by simp [rc, hj]
    rw [this]
    exact cylinder_mono (index_left h l) (g.coeff_past _ j)
  · have : rc g h l j = fun _ => 0 := funext fun ω => by simp [rc, hj]
    rw [this]
    exact isPastCylinder_const S lam _ 0

theorem sum_rc (g : SimpleField S lam) (h : Refines p (gridOf g)) {J : Finset (Channel lam)}
    (hJ : g.supp ⊆ J) (φ : Channel lam → ℝ → ℝ) (hφ : ∀ j, φ j 0 = 0) (M : Channel lam → ℝ → ℝ)
    (ω : S.Ω) :
    ∑ i, ∑ j ∈ g.supp, φ j (g.coeff i j ω) * (M j (g.time i.succ) - M j (g.time i.castSucc)) =
      ∑ l, ∑ j ∈ J, φ j (rc g h l j ω) * (M j (p.time l.succ) - M j (p.time l.castSucc)) := by
  have e : ∀ l, ∑ j ∈ J, φ j (rc g h l j ω) * (M j (p.time l.succ) - M j (p.time l.castSucc)) =
      ∑ j ∈ g.supp, φ j (g.coeff (index h l) j ω) *
        (M j (p.time l.succ) - M j (p.time l.castSucc)) := by
    intro l
    rw [← Finset.sum_subset hJ fun j _ hj => by simp [rc, hj, hφ]]
    exact Finset.sum_congr rfl fun j hj => by simp [rc, hj]
  simp only [e]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin p.size)))]
  exact Finset.sum_congr rfl fun j _ =>
    (sum_refine h (fun i => φ j (g.coeff i j ω)) (M j)).symm

open Classical in
/-- The sum of two simple fields on a common finer grid. -/
noncomputable def addField (g g' : SimpleField S lam) (h : Refines p (gridOf g))
    (h' : Refines p (gridOf g')) : SimpleField S lam where
  size := p.size
  time := p.time
  time_zero := p.time_zero
  time_last := p.time_last
  time_strictMono := p.time_strictMono
  supp := g.supp ∪ g'.supp
  coeff := fun l j ω => rc g h l j ω + rc g' h' l j ω
  coeff_past := fun l j => (cylSpace S lam _).add_mem (rc_cylinder g h l j) (rc_cylinder g' h' l j)

theorem clock_step (p : Grid) (l : Fin p.size) (j : ℕ) :
    0 ≤ (clock lam j (p.time l.succ) : ℝ) - clock lam j (p.time l.castSucc) := by
  rw [sub_nonneg, NNReal.coe_le_coe]
  exact clock_mono lam j (time_mem p _).1 (p.time_strictMono.monotone (Fin.castSucc_lt_succ).le)
    (time_mem p _).2

/-- The gain is superadditive. -/
theorem gain_add {ζ : ℝ} (hζ : 0 ≤ ζ) (g g' : SimpleField S lam) :
    ∃ G : SimpleField S lam, ∀ ω, gain ζ g ω + gain ζ g' ω ≤ gain ζ G ω := by
  classical
  obtain ⟨p, h, h', -⟩ := exists_common (gridOf g) (gridOf g') one_pos
  refine ⟨addField g g' h h', fun ω => ?_⟩
  have i1 := sum_rc g h (J := g.supp ∪ g'.supp) Finset.subset_union_left (fun _ x => x)
    (fun _ => rfl) (fun j t => S.path lam .price j t ω) ω
  have i2 := sum_rc g' h' (J := g.supp ∪ g'.supp) Finset.subset_union_right (fun _ x => x)
    (fun _ => rfl) (fun j t => S.path lam .price j t ω) ω
  have c1 := sum_rc g h (J := g.supp ∪ g'.supp) Finset.subset_union_left
    (fun j x => driftBound ζ lam j * |x|) (fun _ => by simp) (fun j t => (clock lam j t : ℝ)) ω
  have c2 := sum_rc g' h' (J := g.supp ∪ g'.supp) Finset.subset_union_right
    (fun j x => driftBound ζ lam j * |x|) (fun _ => by simp) (fun j t => (clock lam j t : ℝ)) ω
  have e1 : (addField g g' h h').integral .price ω =
      g.integral .price ω + g'.integral .price ω := by
    unfold SimpleField.integral
    rw [i1, i2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr ?_ fun j _ => ?_) rfl
    · simp only [addField]
    · exact add_mul _ _ _
  have e2 : (addField g g' h h').cost ζ ω ≤ g.cost ζ ω + g'.cost ζ ω := by
    unfold SimpleField.cost
    rw [c1, c2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr (s₂ := g.supp ∪ g'.supp) ?_ fun j _ => rfl))
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [addField]
    · rw [← add_mul, ← mul_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_add_le _ _)
        (driftBound_nonneg hζ lam j)) (clock_step p l j)
  unfold gain
  linarith

/-- The gain is positively homogeneous. -/
theorem gain_smul (ζ : ℝ) (g : SimpleField S lam) {c : ℝ} (hc : 0 ≤ c) :
    ∃ G : SimpleField S lam, ∀ ω, gain ζ G ω = c * gain ζ g ω := by
  refine ⟨{ g with
    coeff := fun i j ω => c * g.coeff i j ω
    coeff_past := fun i j => (cylSpace S lam _).smul_mem c (g.coeff_past i j) }, fun ω => ?_⟩
  simp only [gain, SimpleField.integral, SimpleField.cost, mul_sub c, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul, abs_of_nonneg hc]
    ring

theorem gain_zero (ζ : ℝ) (ω : S.Ω) : gain ζ (constField S lam ∅ 0) ω = 0 := by
  simp [gain, SimpleField.integral, SimpleField.cost, constField]

theorem cost_nonneg {ζ : ℝ} (hζ : 0 ≤ ζ) (g : SimpleField S lam) (ω : S.Ω) : 0 ≤ g.cost ζ ω :=
  Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (driftBound_nonneg hζ lam j) (abs_nonneg _)) (clock_step (gridOf g) l j)

theorem integral_stepField (v : StepField S lam p) : ∫ ω, v.integral ω ∂S.P = 0 := by
  have hN := isNoise S lam p v.supp
  obtain ⟨C, -, hC⟩ := ext_bdd v
  have hi : ∀ k z, MemLp (ext v k z) 2 S.P := fun k z =>
    MemLp.of_bound ((measurable_ext v k z).mono (hN.step k).le le_rfl).aestronglyMeasurable C
      (ae_of_all _ (hC k z))
  simp only [integral_eq v subset_rfl]
  rw [integral_finsetSum _ fun k _ =>
    ((hN.step k).memLp_lin (measurable_ext v k) (hi k)).integrable one_le_two]
  refine Finset.sum_eq_zero fun k _ => ?_
  simpa using (hN.step k).integral_lin (measurable_ext v k) (hi k) (H := fun _ => 1)
    measurable_const (memLp_const 1)

theorem price_integral (g : SimpleField S lam) :
    MemLp (g.integral .price) 2 S.P ∧ ∫ ω, g.integral .price ω ∂S.P = 0 := by
  obtain ⟨r, h, h', -⟩ := exists_common (gridOf g) (gridOf (constField S lam ∅ 0)) one_pos
  have e : g.integral .price = (join g (constField S lam ∅ 0) h h').integral := funext fun ω => by
    rw [join_integral]
    simp [SimpleField.integral, constField]
  rw [e]
  exact ⟨memLp_integral _, integral_stepField _⟩

theorem past_le_path {t : ℝ} (ht : t ≤ 1) : S.pastPaths lam t ≤ S.pathSigma lam := by
  rw [← pastPaths_one]
  exact pastPaths_mono S lam ht

theorem measurable_coeff (g : SimpleField S lam) (i : Fin g.size) (j : Channel lam) :
    Measurable[S.pathSigma lam] (g.coeff i j) :=
  (measurable_cylinder (g.coeff_past i j)).mono (past_le_path (time_mem (gridOf g) _).2) le_rfl

theorem measurable_gain (ζ : ℝ) (g : SimpleField S lam) :
    Measurable[S.pathSigma lam] (gain ζ g) := by
  unfold gain SimpleField.integral SimpleField.cost
  refine (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_).sub
    (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_)
  · exact (measurable_coeff g i j).mul
      ((measurable_path_pathSigma S lam _ _ (time_mem (gridOf g) _)).sub
        (measurable_path_pathSigma S lam _ _ (time_mem (gridOf g) _)))
  · exact ((continuous_abs.measurable.comp (measurable_coeff g i j)).const_mul _).mul_const _

theorem memLp_cost (ζ : ℝ) (g : SimpleField S lam) : MemLp (g.cost ζ) 2 S.P := by
  unfold SimpleField.cost
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
  obtain ⟨C, -, hC⟩ := cylinder_bdd (g.coeff_past i j)
  have h1 : MemLp (g.coeff i j) 2 S.P := MemLp.of_bound
    ((measurable_coeff g i j).mono (pathSigma_le S lam) le_rfl).aestronglyMeasurable C
    (ae_of_all _ hC)
  exact (h1.abs.const_mul _).mul_const _

theorem memLp_gain (ζ : ℝ) (g : SimpleField S lam) : MemLp (gain ζ g) 2 S.P :=
  (price_integral g).1.sub (memLp_cost ζ g)

theorem integral_gain_nonpos {ζ : ℝ} (hζ : 0 ≤ ζ) (g : SimpleField S lam) :
    ∫ ω, gain ζ g ω ∂S.P ≤ 0 := by
  unfold gain
  rw [integral_sub ((price_integral g).1.integrable one_le_two)
    ((memLp_cost ζ g).integrable one_le_two), (price_integral g).2]
  have : 0 ≤ ∫ ω, g.cost ζ ω ∂S.P := integral_nonneg fun ω => cost_nonneg hζ g ω
  linarith

/-- The square-integrable functions below some gain. -/
noncomputable def gainCone (S : GaussianPaths.{u}) (lam : ℝ≥0∞) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    PointedCone ℝ (Lp ℝ 2 S.P) where
  carrier := {a | ∃ g : SimpleField S lam, a ≤ᵐ[S.P] gain ζ g}
  add_mem' := by
    rintro a b ⟨g, hg⟩ ⟨g', hg'⟩
    obtain ⟨G, hG⟩ := gain_add hζ g g'
    refine ⟨G, ?_⟩
    filter_upwards [hg, hg', Lp.coeFn_add a b] with ω h1 h2 h3
    rw [h3, Pi.add_apply]
    exact (add_le_add h1 h2).trans (hG ω)
  zero_mem' := by
    refine ⟨constField S lam ∅ 0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 S.P] with ω h1
    rw [h1, gain_zero]
    exact le_rfl
  smul_mem' := by
    rintro ⟨c, hc⟩ a ⟨g, hg⟩
    obtain ⟨G, hG⟩ := gain_smul ζ g hc
    refine ⟨G, ?_⟩
    filter_upwards [hg, Lp.coeFn_smul c a] with ω h1 h2
    change (c • a : Lp ℝ 2 S.P) ω ≤ _
    rw [h2, hG, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h1 hc

/-- Either some gain exceeds `h` up to a small error in `L²`, or a nonnegative square-integrable
function separates `h` from all gains. -/
theorem hedge_or_separate {ζ : ℝ} (hζ : 0 ≤ ζ) {h : S.Ω → ℝ} (hh : MemLp h 2 S.P) {ε : ℝ}
    (hε : 0 < ε) :
    (∃ g : SimpleField S lam, ∫ ω, max (h ω - gain ζ g ω) 0 ^ 2 ∂S.P ≤ ε) ∨
      ∃ D : S.Ω → ℝ, MemLp D 2 S.P ∧ 0 ≤ᵐ[S.P] D ∧ 0 < ∫ ω, D ω * h ω ∂S.P ∧
        ∀ g : SimpleField S lam, ∫ ω, D ω * gain ζ g ω ∂S.P ≤ 0 := by
  have inner_eq : ∀ a b : Lp ℝ 2 S.P, ⟪a, b⟫ = ∫ ω, a ω * b ω ∂S.P := fun a b => by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [mul_comm])
  by_cases hmem : hh.toLp h ∈ closure (gainCone S lam hζ : Set (Lp ℝ 2 S.P))
  · left
    obtain ⟨a, ⟨g, hg⟩, hd⟩ := Metric.mem_closure_iff.1 hmem √ε (Real.sqrt_pos.2 hε)
    refine ⟨g, ?_⟩
    have h1 : ∫ ω, (h ω - a ω) ^ 2 ∂S.P = ‖hh.toLp h - a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp, Lp.coeFn_sub (hh.toLp h) a] with ω h1 h3
      rw [h3, Pi.sub_apply, h1, sq]
    have h2 : ∫ ω, max (h ω - gain ζ g ω) 0 ^ 2 ∂S.P ≤ ∫ ω, (h ω - a ω) ^ 2 ∂S.P := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
        (hh.sub (Lp.memLp a)).integrable_sq ?_
      filter_upwards [hg] with ω hω
      rcases le_total (h ω - gain ζ g ω) 0 with h3 | h3
      · simp only [max_eq_right h3]
        nlinarith [sq_nonneg (h ω - a ω)]
      · simp only [max_eq_left h3]
        exact pow_le_pow_left₀ h3 (by linarith) 2
    refine h2.trans ?_
    rw [h1, ← dist_eq_norm]
    calc dist (hh.toLp h) a ^ 2 ≤ √ε ^ 2 := pow_le_pow_left₀ dist_nonneg hd.le 2
      _ = ε := Real.sq_sqrt hε.le
  · right
    let C : ProperCone ℝ (Lp ℝ 2 S.P) := Submodule.closure (gainCone S lam hζ)
    have hC : hh.toLp h ∉ C := hmem
    obtain ⟨y, hy, hy0⟩ := C.hyperplane_separation' hC
    have hyc : ∀ a ∈ gainCone S lam hζ, 0 ≤ ⟪a, y⟫ := fun a ha => hy a (subset_closure ha)
    have hsub : ∀ {a : S.Ω → ℝ} (ha : MemLp a 2 S.P) (g : SimpleField S lam),
        (∀ ω, a ω ≤ gain ζ g ω) → ∫ ω, -y ω * a ω ∂S.P ≤ 0 := by
      intro a ha g hag
      have h1 := hyc (ha.toLp a) ⟨g, by filter_upwards [ha.coeFn_toLp] with ω hω; rw [hω]; exact hag ω⟩
      rw [inner_eq] at h1
      have h2 : ∫ ω, -y ω * a ω ∂S.P = -∫ ω, (ha.toLp a) ω * y ω ∂S.P := by
        rw [← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [ha.coeFn_toLp] with ω hω
        rw [hω]
        ring
      rw [h2]
      linarith
    have hyL := Lp.memLp y
    refine ⟨fun ω => -y ω, hyL.neg, ?_, ?_, fun g => hsub (memLp_gain ζ g) g fun _ => le_rfl⟩
    · have hm : MemLp (fun ω => min (-y ω) 0) 2 S.P := by
        refine hyL.mono (hyL.aestronglyMeasurable.neg.inf aestronglyMeasurable_const)
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases le_total (-y ω) 0 with h1 | h1
        · rw [min_eq_left h1, abs_neg]
        · rw [min_eq_right h1, abs_zero]
          exact abs_nonneg _
      have h1 := hsub hm (constField S lam ∅ 0) fun ω => by
        rw [gain_zero]; exact min_le_right _ _
      have h2 : 0 ≤ fun ω => -y ω * min (-y ω) 0 := fun ω => by
        rcases le_total (-y ω) 0 with h3 | h3
        · simp only [min_eq_left h3]
          exact mul_self_nonneg _
        · simp only [min_eq_right h3, mul_zero]
          exact le_rfl
      have h3 := (integral_eq_zero_iff_of_nonneg h2 (int_mul hyL.neg hm)).1
        (le_antisymm h1 (integral_nonneg h2))
      filter_upwards [h3] with ω hω
      by_contra hcon
      have h4 : -y ω < 0 := not_le.1 hcon
      simp only [min_eq_left h4.le, Pi.zero_apply] at hω
      exact h4.ne (mul_self_eq_zero.1 hω)
    · rw [inner_eq] at hy0
      have h2 : ∫ ω, -y ω * h ω ∂S.P = -∫ ω, (hh.toLp h) ω * y ω ∂S.P := by
        rw [← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hh.coeFn_toLp] with ω hω
        rw [hω]
        ring
      rw [h2]
      linarith

end Hedge

end ConditionalDriftTestPower
