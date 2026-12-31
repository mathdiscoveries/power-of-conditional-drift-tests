/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.PathDefs
public import ConditionalDriftTestPower.StepDensityStep
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Path increments are independent of the past
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace StepDensity

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞}

/-- All driving Brownian motions together form one Gaussian process. -/
theorem isGaussianProcess_all (S : GaussianPaths.{u}) :
    IsGaussianProcess (fun q : (Score × ℕ) × ℝ≥0 => S.W q.1 q.2) S.P := by
  classical
  refine ⟨fun I => ?_⟩
  have h1 : iIndepFun (fun (z : I.image Prod.fst) ω (t : I.image Prod.snd) => S.W z.1 t.1 ω) S.P :=
    (S.indep.precomp Subtype.val_injective).comp
      (fun _ (w : ℝ≥0 → ℝ) (t : I.image Prod.snd) => w t.1)
      (fun _ => measurable_pi_iff.2 fun t => measurable_pi_apply _)
  have h2 := h1.hasGaussianLaw fun z : I.image Prod.fst =>
    ((S.brownian (z : Score × ℕ)).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw (I.image Prod.snd))
  let L : ((I.image Prod.fst) → (I.image Prod.snd) → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun := fun x q => x ⟨q.1.1, Finset.mem_image_of_mem _ q.2⟩
        ⟨q.1.2, Finset.mem_image_of_mem _ q.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  exact h2.map L

theorem covariance_all (S : GaussianPaths.{u}) (z z' : Score × ℕ) (s t : ℝ≥0) :
    cov[S.W z s, S.W z' t; S.P] = if z = z' then ((min s t : ℝ≥0) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    exact (S.brownian z).toIsPreBrownianReal.covariance_eval s t
  · have : IndepFun (S.W z s) (S.W z' t) S.P :=
      (S.indep.indepFun h).comp (φ := fun w : ℝ≥0 → ℝ => w s) (ψ := fun w : ℝ≥0 → ℝ => w t)
        (measurable_pi_apply _) (measurable_pi_apply _)
    exact this.covariance_eq_zero (S.memLp_two z s) (S.memLp_two z' t)

/-- The increment of a path between two times. -/
noncomputable def pathIncr (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (s t : ℝ) (z : Score × Channel lam)
    (ω : S.Ω) : ℝ := S.path lam z.1 z.2 t ω - S.path lam z.1 z.2 s ω

theorem measurable_pathIncr (s t : ℝ) (z : Score × Channel lam) :
    Measurable (pathIncr S lam s t z) :=
  (measurable_path S lam _ _ _).sub (measurable_path S lam _ _ _)

theorem memLp_path (a : Score) (j : Channel lam) (t : ℝ) : MemLp (S.path lam a j t) 2 S.P :=
  S.memLp_two _ _

theorem integral_path (a : Score) (j : Channel lam) (t : ℝ) : ∫ ω, S.path lam a j t ω ∂S.P = 0 :=
  (S.brownian (a, j.1)).toIsPreBrownianReal.integral_eval _

theorem key_eq (z w : Score × Channel lam) : (z.1, z.2.1) = (w.1, w.2.1) ↔ z = w := by
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Subtype.ext h.2)
  · rintro rfl
    rfl

theorem covariance_path (z w : Score × Channel lam) (s t : ℝ) :
    cov[S.path lam z.1 z.2 s, S.path lam w.1 w.2 t; S.P] =
      if z = w then min (clock lam z.2 s : ℝ) (clock lam w.2 t) else 0 := by
  have := covariance_all S (z.1, z.2.1) (w.1, w.2.1) (clock lam z.2 s) (clock lam w.2 t)
  simp only [key_eq, NNReal.coe_min] at this
  exact this

theorem covariance_incr {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (z w : Score × Channel lam) :
    cov[pathIncr S lam s t z, pathIncr S lam s t w; S.P] =
      if z = w then (clock lam z.2 t : ℝ) - clock lam z.2 s else 0 := by
  unfold pathIncr
  rw [covariance_fun_sub_fun_sub (memLp_path _ _ _) (memLp_path _ _ _) (memLp_path _ _ _)
    (memLp_path _ _ _)]
  simp only [covariance_path]
  split_ifs with h
  · subst h
    have : (clock lam z.2 s : ℝ) ≤ clock lam z.2 t := by exact_mod_cast clock_mono lam z.2 hs hst ht
    rw [min_self, min_self, min_eq_right this, min_eq_left this]
    ring
  · simp

theorem covariance_past_incr {s t y : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hy : 0 ≤ y)
    (hys : y ≤ s) (z w : Score × Channel lam) :
    cov[S.path lam z.1 z.2 y, pathIncr S lam s t w; S.P] = 0 := by
  unfold pathIncr
  rw [covariance_fun_sub_right (memLp_path _ _ _) (memLp_path _ _ _) (memLp_path _ _ _)]
  simp only [covariance_path]
  split_ifs with h
  · subst h
    have h1 : (clock lam z.2 y : ℝ) ≤ clock lam z.2 s := by
      exact_mod_cast clock_mono lam z.2 hy hys (hst.trans ht)
    have h2 : (clock lam z.2 s : ℝ) ≤ clock lam z.2 t := by
      exact_mod_cast clock_mono lam z.2 hs hst ht
    rw [min_eq_left h1, min_eq_left (h1.trans h2), sub_self]
  · simp

theorem isGaussianProcess_incr (s t : ℝ) (T : Set ℝ) :
    IsGaussianProcess (Sum.elim
      (fun (x : (Score × Channel lam) × T) => S.path lam x.1.1 x.1.2 x.2)
      (fun z : Score × Channel lam => pathIncr S lam s t z)) S.P := by
  classical
  refine (isGaussianProcess_all S).of_isGaussianProcess ?_
  rintro (x | z)
  · exact ⟨{((x.1.1, x.1.2.1), clock lam x.1.2 x.2)},
      { toFun := fun w => w ⟨((x.1.1, x.1.2.1), clock lam x.1.2 x.2), by simp⟩
        map_add' := fun a b => by simp
        map_smul' := fun c a => by simp }, fun ω => rfl⟩
  · exact ⟨{((z.1, z.2.1), clock lam z.2 t), ((z.1, z.2.1), clock lam z.2 s)},
      { toFun := fun w => w ⟨((z.1, z.2.1), clock lam z.2 t), by simp⟩ -
          w ⟨((z.1, z.2.1), clock lam z.2 s), by simp⟩
        map_add' := fun a b => by simp; ring
        map_smul' := fun c a => by simp; ring }, fun ω => rfl⟩

theorem pastPaths_le (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (x : ℝ) : S.pastPaths lam x ≤ S.mΩ :=
  iSup_le fun a => iSup_le fun j => iSup_le fun y => (measurable_path S lam a j y).comap_le

theorem measurable_path_past (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (a : Score) (j : Channel lam)
    {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) : Measurable[S.pastPaths lam x] (S.path lam a j y) := by
  refine measurable_iff_comap_le.2 ?_
  exact le_iSup_of_le a (le_iSup_of_le j (le_iSup_of_le ⟨y, hy, hyx⟩ le_rfl))

theorem pastPaths_mono (S : GaussianPaths.{u}) (lam : ℝ≥0∞) {x y : ℝ} (h : x ≤ y) :
    S.pastPaths lam x ≤ S.pastPaths lam y :=
  iSup_le fun a => iSup_le fun j => iSup_le fun t =>
    (measurable_path_past S lam a j t.2.1 (t.2.2.trans h)).comap_le

theorem pastPaths_one (S : GaussianPaths.{u}) (lam : ℝ≥0∞) : S.pastPaths lam 1 = S.pathSigma lam :=
  rfl

/-- Over a time interval the path increments of finitely many channels form a Gaussian step that is
independent of the observed past. -/
theorem isStep_path (S : GaussianPaths.{u}) (lam : ℝ≥0∞) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (J : Finset (Score × Channel lam)) :
    IsStep (S.pastPaths lam s) S.P J (pathIncr S lam s t)
      (fun z => clock lam z.2 t - clock lam z.2 s) := by
  classical
  have hG := isGaussianProcess_incr (S := S) (lam := lam) s t (Set.Icc 0 s)
  refine ⟨pastPaths_le S lam s, measurable_pathIncr s t, ?_, fun a => ?_⟩
  · have hI := hG.indepFun_of_covariance_eq_zero
      (fun x => (measurable_path S lam _ _ _).aemeasurable)
      (fun z => (measurable_pathIncr s t z).aemeasurable)
      (fun x z => covariance_past_incr hs hst ht x.2.2.1 x.2.2.2 x.1 z)
    rw [IndepFun_iff_Indep] at hI
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
    · refine iSup_le fun a => iSup_le fun j => iSup_le fun y => ?_
      rintro _ ⟨A, hA, rfl⟩
      exact ⟨(fun w : (Score × Channel lam) × Set.Icc 0 s → ℝ => w ((a, j), y)) ⁻¹' A,
        measurable_pi_apply _ hA, rfl⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact ⟨(fun (w : Score × Channel lam → ℝ) (z : J) => w z) ⁻¹' A,
        measurable_pi_iff.2 (fun z => measurable_pi_apply _) hA, rfl⟩
  · have hG1 : IsGaussianProcess (fun z : Score × Channel lam => pathIncr S lam s t z) S.P :=
      hG.comp_right Sum.inr
    have hm : ∀ z : Score × Channel lam, MemLp (pathIncr S lam s t z) 2 S.P := fun z =>
      (memLp_path _ _ _).sub (memLp_path _ _ _)
    have h1 : HasGaussianLaw (fun ω => ∑ z ∈ J, a z * pathIncr S lam s t z ω) S.P := by
      simpa only [smul_eq_mul, Pi.smul_apply] using (hG1.smul a).hasGaussianLaw_fun_sum (I := J)
    rw [h1.map_eq_gaussianReal]
    have h0 : ∀ z : Score × Channel lam, ∫ ω, pathIncr S lam s t z ω ∂S.P = 0 := fun z => by
      unfold pathIncr
      rw [integral_sub ((memLp_path _ _ _).integrable one_le_two)
        ((memLp_path _ _ _).integrable one_le_two), integral_path, integral_path, sub_zero]
    congr 1
    · rw [integral_finsetSum _ fun z _ => ((hm z).integrable one_le_two).const_mul _]
      simp [integral_const_mul, h0]
    · congr 1
      rw [variance_fun_sum' fun z _ => (hm z).const_mul _]
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [covariance_const_mul_left, covariance_const_mul_right, covariance_incr hs hst ht]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hz, ite_true]
      rw [NNReal.coe_sub (clock_mono lam z.2 hs hst ht)]
      ring

end StepDensity

end ConditionalDriftTestPower
