/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.StepDensity
public import ConditionalDriftTestPower.HedgeTotal

/-!
# Operations on step fields and approximation by cylinder functions
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory ProbabilityTheory Filter Topology StepDensity
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {p q : Grid}

/-! ### Step fields -/

open Classical in
/-- The step field with prescribed coefficients on the channels of `J`. -/
noncomputable def ofSeq (J : Finset (Score × Channel lam)) (β : ℕ → Score × Channel lam → S.Ω → ℝ)
    (hm : ∀ k z, Measurable[S.pastPaths lam (tm p k)] (β k z))
    (hb : ∀ k z, ∃ C : ℝ, ∀ ω, |β k z ω| ≤ C) : StepField S lam p where
  supp := J
  coeff := fun i z ω => if z ∈ J then β i z ω else 0
  past := fun i z => by
    by_cases hz : z ∈ J
    · simp only [hz, ite_true]
      rw [← tm_castSucc]
      exact hm i z
    · simp only [hz, ite_false]
      exact measurable_const
  bdd := by
    choose C hC using hb
    refine ⟨∑ k ∈ Finset.range p.size, ∑ z ∈ J, |C k z|, fun i z ω => ?_⟩
    have h0 : ∀ k, 0 ≤ ∑ z ∈ J, |C k z| := fun k => Finset.sum_nonneg fun _ _ => abs_nonneg _
    split_ifs with hz
    · refine ((hC i z ω).trans (le_abs_self _)).trans ?_
      refine (Finset.single_le_sum (f := fun z => |C i z|) (fun _ _ => abs_nonneg _) hz).trans ?_
      exact Finset.single_le_sum (f := fun k => ∑ z ∈ J, |C k z|) (fun k _ => h0 k)
        (Finset.mem_range.2 i.2)
    · simpa using Finset.sum_nonneg fun k _ => h0 k
  zero_off := fun i z hz ω => by simp [hz]

theorem ext_ofSeq {J : Finset (Score × Channel lam)} {β : ℕ → Score × Channel lam → S.Ω → ℝ}
    (hm : ∀ k z, Measurable[S.pastPaths lam (tm p k)] (β k z))
    (hb : ∀ k z, ∃ C : ℝ, ∀ ω, |β k z ω| ≤ C) {k : ℕ} (hk : k < p.size) {z : Score × Channel lam}
    (hz : z ∈ J) (ω : S.Ω) : ext (ofSeq J β hm hb) k z ω = β k z ω := by
  rw [ext_fin (ofSeq J β hm hb) ⟨k, hk⟩]
  simp [ofSeq, hz]

theorem ofSeq_integral {J : Finset (Score × Channel lam)} {β : ℕ → Score × Channel lam → S.Ω → ℝ}
    (hm : ∀ k z, Measurable[S.pastPaths lam (tm p k)] (β k z))
    (hb : ∀ k z, ∃ C : ℝ, ∀ ω, |β k z ω| ≤ C) (ω : S.Ω) :
    (ofSeq J β hm hb).integral ω =
      ∑ k ∈ Finset.range p.size, lin J (β k) (dW S lam p k) ω := by
  rw [integral_eq (ofSeq J β hm hb) (J := J) subset_rfl]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun z hz => ?_
  rw [ext_ofSeq hm hb (Finset.mem_range.1 hk) hz]

theorem ofSeq_density {J : Finset (Score × Channel lam)} {β : ℕ → Score × Channel lam → S.Ω → ℝ}
    (hm : ∀ k z, Measurable[S.pastPaths lam (tm p k)] (β k z))
    (hb : ∀ k z, ∃ C : ℝ, ∀ ω, |β k z ω| ≤ C) (ω : S.Ω) :
    (ofSeq J β hm hb).density ω = dens J β (dW S lam p) (dA lam p) p.size ω := by
  rw [density_eq (ofSeq J β hm hb) (J := J) subset_rfl, dens, dens]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  · exact Finset.sum_congr rfl fun z hz => by
      rw [ext_ofSeq hm hb (Finset.mem_range.1 hk) hz]
  · refine congrArg (· / 2) (Finset.sum_congr rfl fun z hz => ?_)
    rw [ext_ofSeq hm hb (Finset.mem_range.1 hk) hz]

/-- A step field on a finer grid. -/
noncomputable def refine (v : StepField S lam p) (h : Refines q p) : StepField S lam q where
  supp := v.supp
  coeff := fun l => v.coeff (index h l)
  past := fun l z => (v.past (index h l) z).mono (pastPaths_mono S lam (index_left h l)) le_rfl
  bdd := v.bdd.imp fun _ hC _ => hC _
  zero_off := fun _ => v.zero_off _

theorem refine_integral (v : StepField S lam p) (h : Refines q p) (ω : S.Ω) :
    (refine v h).integral ω = v.integral ω := by
  simp only [StepField.integral]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin p.size)))]
  exact Finset.sum_congr rfl fun z _ =>
    sum_refine h (fun i => v.coeff i z ω) fun t => S.path lam z.1 z.2 t ω

theorem sum_supp (v : StepField S lam p) {J : Finset (Score × Channel lam)} (hJ : v.supp ⊆ J)
    (ω : S.Ω) : v.integral ω = ∑ i, ∑ z ∈ J, v.coeff i z ω * p.incr S lam i z ω := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_subset hJ fun z _ hz => ?_
  rw [v.zero_off i z hz, zero_mul]

open Classical in
/-- The linear combination `a v + b w` of two step fields on one grid. -/
noncomputable def comb (a b : ℝ) (v w : StepField S lam p) : StepField S lam p where
  supp := v.supp ∪ w.supp
  coeff := fun i z ω => a * v.coeff i z ω + b * w.coeff i z ω
  past := fun i z => ((v.past i z).const_mul a).add ((w.past i z).const_mul b)
  bdd := by
    obtain ⟨C, hC⟩ := v.bdd
    obtain ⟨D, hD⟩ := w.bdd
    refine ⟨|a| * C + |b| * D, fun i z ω => (abs_add_le _ _).trans ?_⟩
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hC i z ω) (abs_nonneg a))
      (mul_le_mul_of_nonneg_left (hD i z ω) (abs_nonneg b))
  zero_off := fun i z hz ω => by
    rw [Finset.mem_union, not_or] at hz
    rw [v.zero_off i z hz.1, w.zero_off i z hz.2]
    simp

theorem comb_integral (a b : ℝ) (v w : StepField S lam p) (ω : S.Ω) :
    (comb a b v w).integral ω = a * v.integral ω + b * w.integral ω := by
  classical
  rw [sum_supp (comb a b v w) (J := v.supp ∪ w.supp) (by simp only [comb]; exact subset_rfl),
    sum_supp v (J := v.supp ∪ w.supp) Finset.subset_union_left,
    sum_supp w (J := v.supp ∪ w.supp) Finset.subset_union_right]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, comb]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by ring

theorem exists_common (p q : Grid) {η : ℝ} (hη : 0 < η) : ∃ r : Grid, Refines r p ∧ Refines r q ∧
    ∀ i : Fin r.size, r.time i.succ - r.time i.castSucc ≤ η := by
  classical
  obtain ⟨r, hr, hm⟩ := exists_grid_mesh (Finset.univ.image p.time ∪ Finset.univ.image q.time) (by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact time_mem _ _) hη
  exact ⟨r, fun i => hr _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
    fun i => hr _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hm⟩

theorem memLp_integral (v : StepField S lam p) : MemLp v.integral 2 S.P := by
  rw [show v.integral = _ from funext (integral_eq v subset_rfl)]
  obtain ⟨C, -, hC⟩ := ext_bdd v
  have hN := isNoise S lam p v.supp
  refine memLp_finsetSum _ fun k _ => (hN.step k).memLp_lin (measurable_ext v k) fun z => ?_
  exact MemLp.of_bound ((measurable_ext v k z).mono (hN.step k).le le_rfl).aestronglyMeasurable C
    (ae_of_all _ (hC k z))

/-- The constants plus the integrals of all step fields. -/
def repSpace (S : GaussianPaths.{u}) (lam : ℝ≥0∞) : Submodule ℝ (S.Ω → ℝ) where
  carrier := {f | ∃ (c : ℝ) (p : Grid) (v : StepField S lam p), ∀ ω, f ω = c + v.integral ω}
  add_mem' := by
    rintro f g ⟨c, p, v, hf⟩ ⟨d, q, w, hg⟩
    obtain ⟨r, h1, h2, -⟩ := exists_common p q one_pos
    refine ⟨c + d, r, comb 1 1 (refine v h1) (refine w h2), fun ω => ?_⟩
    rw [comb_integral, refine_integral, refine_integral, Pi.add_apply, hf, hg]
    ring
  zero_mem' := by
    obtain ⟨r, -⟩ := exists_grid ∅ (by simp)
    exact ⟨0, r, ⟨∅, fun _ _ _ => 0, fun _ _ => measurable_const, ⟨0, by simp⟩, by simp⟩,
      fun ω => by simp [StepField.integral]⟩
  smul_mem' := by
    rintro a f ⟨c, p, v, hf⟩
    refine ⟨a * c, p, comb a 0 v v, fun ω => ?_⟩
    rw [comb_integral, Pi.smul_apply, hf, smul_eq_mul]
    ring

/-! ### Cylinder functions -/

/-- The bounded continuous functions of finitely many path values up to time `x`. -/
def cylSpace (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (x : ℝ) : Submodule ℝ (S.Ω → ℝ) where
  carrier := {f | S.IsPastCylinder lam x f}
  add_mem' := by
    rintro f g ⟨N, a, j, s, F, hs, hf⟩ ⟨N', a', j', s', F', hs', hg⟩
    refine ⟨N + N', Fin.append a a', Fin.append j j', Fin.append s s',
      F.compContinuous ⟨fun y i => y (Fin.castAdd N' i), by fun_prop⟩ +
        F'.compContinuous ⟨fun y i => y (Fin.natAdd N i), by fun_prop⟩, fun i => ?_, fun ω => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using hs i
      · simpa using hs' i
    · simp [hf, hg]
  zero_mem' := isPastCylinder_const S lam x 0
  smul_mem' := by
    rintro c f ⟨N, a, j, s, F, hs, hf⟩
    exact ⟨N, a, j, s, c • F, hs, fun ω => by simp [hf]⟩

theorem cylinder_comp {x : ℝ} {f : S.Ω → ℝ} (h : S.IsPastCylinder lam x f) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) :
    S.IsPastCylinder lam x fun ω => φ (f ω) := by
  obtain ⟨N, a, j, s, F, hs, hf⟩ := h
  exact ⟨N, a, j, s, BoundedContinuousFunction.ofNormedAddCommGroup (fun y => φ (F y))
    (hφ.comp F.continuous) C (fun y => hC _), hs, fun ω => by simp [hf]⟩

theorem cylinder_cos {x : ℝ} (T : Finset ((Score × Channel lam) × Set.Icc (0 : ℝ) x))
    (θ : (Score × Channel lam) × Set.Icc (0 : ℝ) x → ℝ) (φ : ℝ) :
    S.IsPastCylinder lam x fun ω =>
      Real.cos (∑ i ∈ T, θ i * S.path lam i.1.1 i.1.2 i.2 ω + φ) := by
  let e := T.equivFin.symm
  refine ⟨T.card, fun i => (e i).1.1.1, fun i => (e i).1.1.2, fun i => (e i).1.2,
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : Fin T.card → ℝ => Real.cos (∑ i, θ (e i) * y i + φ)) (by fun_prop) 1
      (fun y => Real.abs_cos_le_one _), fun i => ⟨(e i).1.2.2.1, (e i).1.2.2.2⟩, fun ω => ?_⟩
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  congr 2
  rw [← Finset.sum_coe_sort T, ← e.sum_comp]

theorem past_eq_comap (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (x : ℝ) : S.pastPaths lam x ≤
    MeasurableSpace.comap (fun ω (i : (Score × Channel lam) × Set.Icc (0 : ℝ) x) =>
      S.path lam i.1.1 i.1.2 i.2 ω) inferInstance := by
  refine iSup_le fun a => iSup_le fun j => iSup_le fun y => ?_
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨(fun w : (Score × Channel lam) × Set.Icc 0 x → ℝ => w ((a, j), y)) ⁻¹' A,
    measurable_pi_apply _ hA, rfl⟩

/-- A square-integrable function that is orthogonal to all cosines, with every phase `φ`, of finite
linear combinations of path values up to time `x` is orthogonal to every square-integrable function
of the past at `x`. -/
theorem orth_past {x : ℝ} {g : S.Ω → ℝ} (hg : MemLp g 2 S.P)
    (h : ∀ (T : Finset ((Score × Channel lam) × Set.Icc (0 : ℝ) x))
      (θ : (Score × Channel lam) × Set.Icc (0 : ℝ) x → ℝ) (φ : ℝ),
      ∫ ω, g ω * Real.cos (∑ i ∈ T, θ i * S.path lam i.1.1 i.1.2 i.2 ω + φ) ∂S.P = 0)
    {H : S.Ω → ℝ} (hH : Measurable[S.pastPaths lam x] H) (hi : MemLp H 2 S.P) :
    ∫ ω, g ω * H ω ∂S.P = 0 := by
  have hX : ∀ i : (Score × Channel lam) × Set.Icc (0 : ℝ) x,
      Measurable (S.path lam i.1.1 i.1.2 i.2) := fun i => measurable_path S lam i.1.1 i.1.2 i.2
  have hH' := hH.mono (past_eq_comap S lam x) le_rfl
  have hgH : Integrable (fun ω => g ω * H ω) S.P := hg.integrable_mul hi
  exact integral_eq_zero_of_trig (X := fun i : (Score × Channel lam) × Set.Icc (0 : ℝ) x =>
    S.path lam i.1.1 i.1.2 i.2) hX (hg.integrable one_le_two) h hH' hgH

/-- A function of the past with values in `[a, b]` is approximated in `L²` by bounded continuous
functions of finitely many past path values with values in `[a, b]`. -/
theorem approx_cylinder {x a b : ℝ} (hab : a ≤ b) {h : S.Ω → ℝ}
    (hh : Measurable[S.pastPaths lam x] h) (hb : ∀ ω, a ≤ h ω ∧ h ω ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : S.Ω → ℝ, S.IsPastCylinder lam x f ∧ (∀ ω, a ≤ f ω ∧ f ω ≤ b) ∧
      ∫ ω, (h ω - f ω) ^ 2 ∂S.P ≤ ε := by
  have hLp : ∀ f ∈ cylSpace S lam x, MemLp f 2 S.P := fun f hf => by
    obtain ⟨C, -, hC⟩ := cylinder_bdd (S := S) (lam := lam) (t := x) hf
    exact MemLp.of_bound ((measurable_cylinder hf).mono (pastPaths_le S lam x)
      le_rfl).aestronglyMeasurable C (ae_of_all _ hC)
  have hhb : ∀ ω, |h ω| ≤ max |a| |b| := fun ω => abs_le_max_abs_abs (hb ω).1 (hb ω).2
  have hhL : MemLp h 2 S.P := MemLp.of_bound (hh.mono (pastPaths_le S lam x)
    le_rfl).aestronglyMeasurable _ (ae_of_all _ hhb)
  obtain ⟨f, hf, hfe⟩ := approx_of_orth (cylSpace S lam x) hLp hhL
    (fun g hg hgo => orth_past hg (fun T θ φ => hgo _ (cylinder_cos T θ φ)) hh hhL) hε
  have hclip : ∀ y, |max a (min b y)| ≤ max |a| |b| := fun y =>
    abs_le_max_abs_abs (le_max_left _ _) (max_le hab (min_le_left _ _))
  have hf' := cylinder_comp (S := S) (lam := lam) (x := x) hf (φ := fun y => max a (min b y))
    (by fun_prop) hclip
  refine ⟨_, hf', fun ω => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
    le_trans (integral_mono (hhL.sub (hLp _ hf')).integrable_sq (hhL.sub (hLp _ hf)).integrable_sq
      fun ω => ?_) hfe⟩
  show (h ω - max a (min b (f ω))) ^ 2 ≤ (h ω - f ω) ^ 2
  obtain ⟨h1, h2⟩ := hb ω
  rcases le_total (f ω) b with h3 | h3
  · rw [min_eq_right h3]
    rcases le_total a (f ω) with h4 | h4
    · rw [max_eq_right h4]
    · rw [max_eq_left h4]
      nlinarith
  · rw [min_eq_left h3, max_eq_right hab]
    nlinarith

end Hedge

end ConditionalDriftTestPower
