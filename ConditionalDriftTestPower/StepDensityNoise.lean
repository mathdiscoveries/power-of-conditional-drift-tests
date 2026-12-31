/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.StepDensityGrid
public import ConditionalDriftTestPower.StepDensityPaths
public import ConditionalDriftTestPower.StepDensitySeq

/-!
# The increments of the paths over a grid as a sequence of Gaussian steps
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace StepDensity

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {p : Grid}

/-- The grid time with index `k`, constant after the last one. -/
def tm (p : Grid) (k : ℕ) : ℝ := p.time ⟨min k p.size, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem tm_mem (p : Grid) (k : ℕ) : tm p k ∈ Set.Icc (0 : ℝ) 1 := time_mem p _

theorem tm_mono (p : Grid) : Monotone (tm p) := fun _ _ h =>
  p.time_strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right _ h))

theorem tm_zero (p : Grid) : tm p 0 = 0 := by
  rw [← p.time_zero]
  exact congrArg p.time (Fin.ext (Nat.zero_min _))

theorem tm_size (p : Grid) : tm p p.size = 1 := by
  rw [← p.time_last]
  exact congrArg p.time (Fin.ext (min_self _))

theorem tm_castSucc (p : Grid) (i : Fin p.size) : tm p i = p.time i.castSucc :=
  congrArg p.time (Fin.ext (min_eq_left i.2.le))

theorem tm_succ (p : Grid) (i : Fin p.size) : tm p (i + 1) = p.time i.succ :=
  congrArg p.time (Fin.ext (min_eq_left i.2))

theorem tm_eq (p : Grid) (i : Fin (p.size + 1)) : tm p i = p.time i :=
  congrArg p.time (Fin.ext (min_eq_left (Nat.lt_succ_iff.1 i.2)))

/-- The increments of the paths over the interval with index `k`. -/
noncomputable def dW (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (p : Grid) (k : ℕ) :
    Score × Channel lam → S.Ω → ℝ := pathIncr S lam (tm p k) (tm p (k + 1))

/-- The increments of the clocks over the interval with index `k`. -/
noncomputable def dA (lam : ℝ≥0∞) (p : Grid) (k : ℕ) (z : Score × Channel lam) : ℝ≥0 :=
  clock lam z.2 (tm p (k + 1)) - clock lam z.2 (tm p k)

theorem coe_dA (k : ℕ) (z : Score × Channel lam) :
    (dA lam p k z : ℝ) = clock lam z.2 (tm p (k + 1)) - clock lam z.2 (tm p k) :=
  NNReal.coe_sub (clock_mono lam z.2 (tm_mem p k).1 (tm_mono p k.le_succ) (tm_mem p _).2)

/-- The path increments over a grid are a sequence of Gaussian steps. -/
theorem isNoise (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (p : Grid) (J : Finset (Score × Channel lam)) :
    IsNoise (fun k => S.pastPaths lam (tm p k)) S.P J (dW S lam p) (dA lam p) where
  mono := fun _ _ h => pastPaths_mono S lam (tm_mono p h)
  step := fun k => isStep_path S lam (tm_mem p k).1 (tm_mono p k.le_succ) (tm_mem p _).2 J
  adapted := fun k z =>
    (measurable_path_past S lam z.1 z.2 (tm_mem p _).1 le_rfl).sub
      (measurable_path_past S lam z.1 z.2 (tm_mem p _).1 (tm_mono p k.le_succ))

/-- The coefficients of a step field, indexed by all natural numbers. -/
noncomputable def ext (v : StepField S lam p) (k : ℕ) (z : Score × Channel lam) (ω : S.Ω) : ℝ :=
  if h : k < p.size then v.coeff ⟨k, h⟩ z ω else 0

theorem ext_fin (v : StepField S lam p) (i : Fin p.size) (z : Score × Channel lam) (ω : S.Ω) :
    ext v i z ω = v.coeff i z ω := by
  simp [ext]

theorem measurable_ext (v : StepField S lam p) (k : ℕ) (z : Score × Channel lam) :
    Measurable[S.pastPaths lam (tm p k)] (ext v k z) := by
  by_cases h : k < p.size
  · have : ext v k z = v.coeff ⟨k, h⟩ z := funext fun ω => by simp [ext, h]
    rw [this, tm_castSucc p ⟨k, h⟩]
    exact v.past _ _
  · have : ext v k z = fun _ => 0 := funext fun ω => by simp [ext, h]
    rw [this]
    exact measurable_const

theorem ext_bdd (v : StepField S lam p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k z ω, |ext v k z ω| ≤ C := by
  obtain ⟨C, hC⟩ := v.bdd
  refine ⟨max C 0, le_max_right _ _, fun k z ω => ?_⟩
  unfold ext
  split_ifs with h
  · exact (hC _ _ _).trans (le_max_left _ _)
  · simp

theorem quad_ext_bdd (v : StepField S lam p) (J : Finset (Score × Channel lam)) (k : ℕ) :
    ∃ B : ℝ, ∀ ω, quad J (ext v k) (dA lam p k) ω ≤ B := by
  obtain ⟨C, -, hC⟩ := ext_bdd v
  exact ⟨_, fun ω => quad_le (hC k) ω⟩

theorem lin_ext (v : StepField S lam p) {J : Finset (Score × Channel lam)} (hJ : v.supp ⊆ J)
    (i : Fin p.size) (ω : S.Ω) : lin J (ext v i) (dW S lam p i) ω =
      ∑ z ∈ v.supp, v.coeff i z ω * p.incr S lam i z ω := by
  rw [lin, ← Finset.sum_subset hJ]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [ext_fin, dW, pathIncr, tm_castSucc, tm_succ, Grid.incr]
  · intro z _ hz
    rw [ext_fin, v.zero_off i z hz, zero_mul]

theorem quad_ext (v : StepField S lam p) {J : Finset (Score × Channel lam)} (hJ : v.supp ⊆ J)
    (i : Fin p.size) (ω : S.Ω) : quad J (ext v i) (dA lam p i) ω =
      ∑ z ∈ v.supp, v.coeff i z ω ^ 2 * p.mass lam i z.2 := by
  rw [quad, ← Finset.sum_subset hJ]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [ext_fin, coe_dA, tm_castSucc, tm_succ, Grid.mass]
  · intro z _ hz
    rw [ext_fin, v.zero_off i z hz]
    simp

theorem integral_eq (v : StepField S lam p) {J : Finset (Score × Channel lam)} (hJ : v.supp ⊆ J)
    (ω : S.Ω) :
    v.integral ω = ∑ k ∈ Finset.range p.size, lin J (ext v k) (dW S lam p k) ω := by
  rw [Finset.sum_range, StepField.integral]
  exact Finset.sum_congr rfl fun i _ => (lin_ext v hJ i ω).symm

theorem energy_eq (v : StepField S lam p) {J : Finset (Score × Channel lam)} (hJ : v.supp ⊆ J)
    (ω : S.Ω) :
    v.energy ω = ∑ k ∈ Finset.range p.size, quad J (ext v k) (dA lam p k) ω := by
  rw [Finset.sum_range, StepField.energy]
  exact Finset.sum_congr rfl fun i _ => (quad_ext v hJ i ω).symm

theorem density_eq (v : StepField S lam p) {J : Finset (Score × Channel lam)} (hJ : v.supp ⊆ J)
    (ω : S.Ω) : v.density ω = dens J (ext v) (dW S lam p) (dA lam p) p.size ω := by
  rw [StepField.density, dens, integral_eq v hJ, energy_eq v hJ, Finset.sum_sub_distrib,
    Finset.sum_div]

/-! ### Cylinder functions -/

theorem measurable_cylinder {t : ℝ} {g : S.Ω → ℝ} (h : S.IsPastCylinder lam t g) :
    Measurable[S.pastPaths lam t] g := by
  obtain ⟨N, a, j, s, F, hs, hg⟩ := h
  have : g = fun ω => F fun i => S.path lam (a i) (j i) (s i) ω := funext hg
  rw [this]
  exact F.continuous.measurable.comp
    ((@measurable_pi_iff _ _ _ (S.pastPaths lam t) _ _).2 fun i =>
      measurable_path_past S lam _ _ (hs i).1 (hs i).2)

theorem cylinder_bdd {t : ℝ} {g : S.Ω → ℝ} (h : S.IsPastCylinder lam t g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, |g ω| ≤ C := by
  obtain ⟨N, a, j, s, F, hs, hg⟩ := h
  exact ⟨‖F‖, norm_nonneg _, fun ω => by rw [hg]; exact F.norm_coe_le_norm _⟩

/-! ### Simple fields as step fields -/

/-- The partition of a simple field. -/
def gridOf (u : SimpleField S lam) : Grid := ⟨u.size, u.time, u.time_zero, u.time_last, u.time_strictMono⟩

open Classical in
/-- The common coefficients of two simple fields on a finer grid. -/
noncomputable def joinCoeff (u w : SimpleField S lam) (hu : Refines p (gridOf u))
    (hw : Refines p (gridOf w)) (l : Fin p.size) (z : Score × Channel lam) (ω : S.Ω) : ℝ :=
  match z.1 with
  | .price => if z.2 ∈ u.supp then u.coeff (index hu l) z.2 ω else 0
  | .orth => if z.2 ∈ w.supp then w.coeff (index hw l) z.2 ω else 0

theorem coeff_bdd (u : SimpleField S lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ j ∈ u.supp, ∀ ω, |u.coeff i j ω| ≤ C := by
  choose C h0 hC using fun i j => cylinder_bdd (u.coeff_past i j)
  refine ⟨∑ i, ∑ j ∈ u.supp, C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 i j,
    fun i j hj ω => (hC i j ω).trans ?_⟩
  refine (Finset.single_le_sum (f := fun j => C i j) (fun j _ => h0 i j) hj).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j ∈ u.supp, C i j)
    (fun i _ => Finset.sum_nonneg fun j _ => h0 i j) (Finset.mem_univ i)

open Classical in
/-- Two simple fields as one step field on a finer grid. -/
noncomputable def join (u w : SimpleField S lam) (hu : Refines p (gridOf u))
    (hw : Refines p (gridOf w)) : StepField S lam p where
  supp := ({Score.price} ×ˢ u.supp) ∪ ({Score.orth} ×ˢ w.supp)
  coeff := joinCoeff u w hu hw
  past := by
    rintro l ⟨a, j⟩
    have h1 := (measurable_cylinder (u.coeff_past (index hu l) j)).mono
      (pastPaths_mono S lam (index_left hu l)) le_rfl
    have h2 := (measurable_cylinder (w.coeff_past (index hw l) j)).mono
      (pastPaths_mono S lam (index_left hw l)) le_rfl
    cases a
    · by_cases h : j ∈ u.supp
      · rw [show joinCoeff u w hu hw l (Score.price, j) = u.coeff (index hu l) j from
          funext fun ω => by simp [joinCoeff, h]]
        exact h1
      · rw [show joinCoeff u w hu hw l (Score.price, j) = fun _ => 0 from
          funext fun ω => by simp [joinCoeff, h]]
        exact measurable_const
    · by_cases h : j ∈ w.supp
      · rw [show joinCoeff u w hu hw l (Score.orth, j) = w.coeff (index hw l) j from
          funext fun ω => by simp [joinCoeff, h]]
        exact h2
      · rw [show joinCoeff u w hu hw l (Score.orth, j) = fun _ => 0 from
          funext fun ω => by simp [joinCoeff, h]]
        exact measurable_const
  bdd := by
    obtain ⟨C, hC0, hC⟩ := coeff_bdd u
    obtain ⟨D, hD0, hD⟩ := coeff_bdd w
    refine ⟨C + D, ?_⟩
    rintro l ⟨a, j⟩ ω
    cases a
    · by_cases h : j ∈ u.supp
      · simpa [joinCoeff, h] using (hC _ j h ω).trans (by linarith)
      · simpa [joinCoeff, h] using add_nonneg hC0 hD0
    · by_cases h : j ∈ w.supp
      · simpa [joinCoeff, h] using (hD _ j h ω).trans (by linarith)
      · simpa [joinCoeff, h] using add_nonneg hC0 hD0
  zero_off := by
    rintro l ⟨a, j⟩ h ω
    cases a
    · have : j ∉ u.supp := fun hj => h (by simp [hj])
      simp [joinCoeff, this]
    · have : j ∉ w.supp := fun hj => h (by simp [hj])
      simp [joinCoeff, this]

theorem sum_join (u w : SimpleField S lam) (hu : Refines p (gridOf u))
    (hw : Refines p (gridOf w)) (ω : S.Ω) (f : ℝ → ℝ) (M : Score × Channel lam → ℝ → ℝ) :
    ∑ l, ∑ z ∈ (join u w hu hw).supp, f ((join u w hu hw).coeff l z ω) *
        (M z (p.time l.succ) - M z (p.time l.castSucc)) =
      (∑ i, ∑ j ∈ u.supp, f (u.coeff i j ω) *
        (M (.price, j) (u.time i.succ) - M (.price, j) (u.time i.castSucc))) +
      ∑ i, ∑ j ∈ w.supp, f (w.coeff i j ω) *
        (M (.orth, j) (w.time i.succ) - M (.orth, j) (w.time i.castSucc)) := by
  classical
  have hd : Disjoint (({Score.price} : Finset Score) ×ˢ u.supp)
      (({Score.orth} : Finset Score) ×ˢ w.supp) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, j⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact Score.noConfusion (h1.1.symm.trans h2.1)
  have e : ∀ l, ∑ z ∈ (join u w hu hw).supp, f ((join u w hu hw).coeff l z ω) *
        (M z (p.time l.succ) - M z (p.time l.castSucc)) =
      (∑ j ∈ u.supp, f (u.coeff (index hu l) j ω) *
        (M (.price, j) (p.time l.succ) - M (.price, j) (p.time l.castSucc))) +
      ∑ j ∈ w.supp, f (w.coeff (index hw l) j ω) *
        (M (.orth, j) (p.time l.succ) - M (.orth, j) (p.time l.castSucc)) := by
    intro l
    simp only [join]
    rw [Finset.sum_union (by convert hd), Finset.sum_product, Finset.sum_product,
      Finset.sum_singleton, Finset.sum_singleton]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by simp [joinCoeff, hj]
    · exact Finset.sum_congr rfl fun j hj => by simp [joinCoeff, hj]
  simp only [e, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin u.size)))]
    exact Finset.sum_congr rfl fun j _ =>
      sum_refine hu (fun i => f (u.coeff i j ω)) (M (.price, j))
  · rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin w.size)))]
    exact Finset.sum_congr rfl fun j _ =>
      sum_refine hw (fun i => f (w.coeff i j ω)) (M (.orth, j))

theorem join_integral (u w : SimpleField S lam) (hu : Refines p (gridOf u))
    (hw : Refines p (gridOf w)) (ω : S.Ω) :
    (join u w hu hw).integral ω = u.integral .price ω + w.integral .orth ω :=
  sum_join u w hu hw ω (fun x => x) fun z t => S.path lam z.1 z.2 t ω

theorem join_energy (u w : SimpleField S lam) (hu : Refines p (gridOf u))
    (hw : Refines p (gridOf w)) (ω : S.Ω) :
    (join u w hu hw).energy ω = u.energy ω + w.energy ω :=
  sum_join u w hu hw ω (fun x => x ^ 2) fun z t => (clock lam z.2 t : ℝ)

end StepDensity

end ConditionalDriftTestPower
