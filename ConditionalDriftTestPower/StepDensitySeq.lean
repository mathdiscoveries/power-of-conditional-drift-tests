/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.StepDensityMoments

/-!
# Sequences of Gaussian steps and their exponential densities
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace StepDensity

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω ι : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {J : Finset ι}

section One

variable {Δ : ι → Ω → ℝ} {v : ι → ℝ≥0}

theorem lin_single [DecidableEq ι] {z : ι} (hz : z ∈ J) (ω : Ω) :
    lin J (fun w _ => if w = z then 1 else 0) Δ ω = Δ z ω := by
  simp [lin, hz]

theorem quad_const (c : ι → ℝ) (ω ω' : Ω) :
    quad J (fun w _ => c w) v ω = quad J (fun w _ => c w) v ω' := rfl

theorem IsStep.entry_mean (h : IsStep m P J Δ v) {z : ι} (hz : z ∈ J) {H : Ω → ℝ}
    (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * Δ z ω) P ∧ ∫ ω, H ω * Δ z ω ∂P = 0 := by
  classical
  have := h.mean (a := fun w _ => if w = z then 1 else 0) (fun _ => measurable_const)
    (B := ∑ w ∈ J, (if w = z then (1 : ℝ) else 0) ^ 2 * v w) (fun ω => le_rfl) hH hi
  simpa only [lin_single hz] using this

theorem IsStep.entry_sq (h : IsStep m P J Δ v) {z : ι} (hz : z ∈ J) {H : Ω → ℝ}
    (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * Δ z ω ^ 2) P ∧
      ∫ ω, H ω * Δ z ω ^ 2 ∂P = v z * ∫ ω, H ω ∂P := by
  classical
  have := h.second (a := fun w _ => if w = z then 1 else 0) (fun _ => measurable_const)
    (B := ∑ w ∈ J, (if w = z then (1 : ℝ) else 0) ^ 2 * v w) (fun ω => le_rfl) hH hi
  have hq : ∀ ω : Ω, quad J (fun w _ => if w = z then 1 else 0) v ω = v z := fun ω => by
    simp [quad, hz]
  simp only [lin_single hz, hq, integral_mul_const] at this
  rw [mul_comm]
  exact this

theorem IsStep.entry_mul (h : IsStep m P J Δ v) {z w : ι} (hz : z ∈ J) (hw : w ∈ J) (hzw : z ≠ w)
    {H : Ω → ℝ} (hH : Measurable[m] H) (hi : Integrable H P) :
    Integrable (fun ω => H ω * (Δ z ω * Δ w ω)) P ∧ ∫ ω, H ω * (Δ z ω * Δ w ω) ∂P = 0 := by
  classical
  have h1 := h.second (a := fun x _ => (if x = z then 1 else 0) + (if x = w then 1 else 0))
    (fun _ => measurable_const)
    (B := ∑ x ∈ J, ((if x = z then (1 : ℝ) else 0) + (if x = w then 1 else 0)) ^ 2 * v x)
    (fun ω => le_rfl) hH hi
  have hl : ∀ ω : Ω, lin J (fun x _ => (if x = z then 1 else 0) + (if x = w then 1 else 0)) Δ ω =
      Δ z ω + Δ w ω := fun ω => by simp [lin, add_mul, Finset.sum_add_distrib, hz, hw]
  have hq : ∀ ω : Ω, quad J (fun x _ => (if x = z then 1 else 0) + (if x = w then 1 else 0)) v ω =
      v z + v w := fun ω => by
    have e : ∀ x, ((if x = z then (1 : ℝ) else 0) + (if x = w then 1 else 0)) ^ 2 * v x =
        (if x = z then (v x : ℝ) else 0) + (if x = w then (v x : ℝ) else 0) := fun x => by
      by_cases h1 : x = z
      · have : x ≠ w := fun h2 => hzw (h1.symm.trans h2)
        simp [h1, hzw]
      · by_cases h2 : x = w
        · simp [h2, Ne.symm hzw]
        · simp [h1, h2]
    simp only [quad, e, Finset.sum_add_distrib, Finset.sum_ite_eq', hz, hw, ite_true]
  simp only [hl, hq, integral_mul_const] at h1
  have h2 := h.entry_sq hz hH hi
  have h3 := h.entry_sq hw hH hi
  have e : (fun ω => H ω * (Δ z ω * Δ w ω)) = fun ω =>
      (H ω * (Δ z ω + Δ w ω) ^ 2 - (H ω * Δ z ω ^ 2 + H ω * Δ w ω ^ 2)) / 2 := by
    funext ω; ring
  rw [e]
  have i := h2.1.fun_add h3.1
  refine ⟨(h1.1.sub' i).div_const 2, ?_⟩
  rw [integral_div, integral_sub h1.1 i, integral_add h2.1 h3.1, h1.2, h2.2, h3.2]
  ring

theorem IsStep.memLp_mul (h : IsStep m P J Δ v) {z : ι} (hz : z ∈ J) {H : Ω → ℝ}
    (hH : Measurable[m] H) (hi : MemLp H 2 P) : MemLp (fun ω => H ω * Δ z ω) 2 P := by
  have hm : Measurable fun ω => H ω * Δ z ω := (hH.mono h.le le_rfl).mul (h.meas z)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  have := (h.entry_sq hz (H := fun ω => H ω ^ 2) (hH.pow_const 2) hi.integrable_sq).1
  simpa only [mul_pow] using this

theorem IsStep.memLp_lin (h : IsStep m P J Δ v) {a : ι → Ω → ℝ} (ha : ∀ z, Measurable[m] (a z))
    (hi : ∀ z, MemLp (a z) 2 P) : MemLp (lin J a Δ) 2 P := by
  unfold lin
  exact memLp_finsetSum _ fun z hz => h.memLp_mul hz (ha z) (hi z)

/-- A step has mean zero against every square-integrable function of the past. -/
theorem IsStep.integral_lin (h : IsStep m P J Δ v) {a : ι → Ω → ℝ} (ha : ∀ z, Measurable[m] (a z))
    (hi : ∀ z, MemLp (a z) 2 P) {H : Ω → ℝ} (hH : Measurable[m] H) (hHi : MemLp H 2 P) :
    ∫ ω, H ω * lin J a Δ ω ∂P = 0 := by
  have h1 : ∀ z ∈ J, Integrable (fun ω => (H ω * a z ω) * Δ z ω) P ∧
      ∫ ω, (H ω * a z ω) * Δ z ω ∂P = 0 := fun z hz =>
    h.entry_mean hz (hH.mul (ha z)) (hHi.integrable_mul (hi z))
  simp only [lin, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun z hz => (h1 z hz).1]
  exact Finset.sum_eq_zero fun z hz => (h1 z hz).2

theorem IsStep.integral_lin_mul_entry (h : IsStep m P J Δ v) {a : ι → Ω → ℝ}
    (ha : ∀ z, Measurable[m] (a z)) (hi : ∀ z, MemLp (a z) 2 P) {H : Ω → ℝ} (hH : Measurable[m] H)
    (hHi : MemLp H 2 P) {w : ι} (hw : w ∈ J) :
    ∫ ω, lin J a Δ ω * (H ω * Δ w ω) ∂P = v w * ∫ ω, a w ω * H ω ∂P := by
  classical
  have hI : ∀ z, Integrable (fun ω => a z ω * H ω) P := fun z => (hi z).integrable_mul hHi
  have e : ∀ ω, lin J a Δ ω * (H ω * Δ w ω) = ∑ z ∈ J, (a z ω * H ω) * (Δ z ω * Δ w ω) := fun ω => by
    rw [lin, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h1 : ∀ z ∈ J, Integrable (fun ω => (a z ω * H ω) * (Δ z ω * Δ w ω)) P ∧
      ∫ ω, (a z ω * H ω) * (Δ z ω * Δ w ω) ∂P = if z = w then v w * ∫ ω, a w ω * H ω ∂P else 0 := by
    intro z hz
    split_ifs with hzw
    · subst hzw
      simpa only [pow_two] using
        h.entry_sq hz (H := fun ω => a z ω * H ω) ((ha z).mul hH) (hI z)
    · exact h.entry_mul hz hw hzw ((ha z).mul hH) (hI z)
  simp only [e]
  rw [integral_finsetSum _ fun z hz => (h1 z hz).1, Finset.sum_congr rfl fun z hz => (h1 z hz).2]
  simp [hw]

theorem IsStep.integral_lin_mul_lin (h : IsStep m P J Δ v) {a b : ι → Ω → ℝ}
    (ha : ∀ z, Measurable[m] (a z)) (hi : ∀ z, MemLp (a z) 2 P)
    (hb : ∀ z, Measurable[m] (b z)) (hib : ∀ z, MemLp (b z) 2 P) :
    ∫ ω, lin J a Δ ω * lin J b Δ ω ∂P = ∑ z ∈ J, v z * ∫ ω, a z ω * b z ω ∂P := by
  have e : ∀ ω, lin J a Δ ω * lin J b Δ ω = ∑ z ∈ J, lin J a Δ ω * (b z ω * Δ z ω) := fun ω => by
    rw [← Finset.mul_sum]; rfl
  simp only [e]
  have hI : ∀ z ∈ J, Integrable (fun ω => lin J a Δ ω * (b z ω * Δ z ω)) P := fun z hz =>
    (h.memLp_lin ha hi).integrable_mul (h.memLp_mul hz (hb z) (hib z))
  rw [integral_finsetSum _ hI]
  exact Finset.sum_congr rfl fun z hz => h.integral_lin_mul_entry ha hi (hb z) (hib z) hz

end One

/-- A sequence of Gaussian steps, each independent of the past before it. -/
structure IsNoise (F : ℕ → MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (J : Finset ι) (Δ : ℕ → ι → Ω → ℝ) (v : ℕ → ι → ℝ≥0) : Prop where
  mono : Monotone F
  step : ∀ k, IsStep (F k) P J (Δ k) (v k)
  adapted : ∀ k z, Measurable[F (k + 1)] (Δ k z)

variable {F : ℕ → MeasurableSpace Ω} {Δ : ℕ → ι → Ω → ℝ} {v : ℕ → ι → ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem IsNoise.lin_adapted (h : IsNoise F P J Δ v) {a : ι → Ω → ℝ} {k : ℕ}
    (ha : ∀ z, Measurable[F k] (a z)) : Measurable[F (k + 1)] (lin J a (Δ k)) := by
  unfold lin
  exact Finset.measurable_fun_sum _ fun z _ =>
    ((ha z).mono (h.mono k.le_succ) le_rfl).mul (h.adapted k z)

/-- The exponential density after `n` steps. -/
noncomputable def dens (J : Finset ι) (a Δ : ℕ → ι → Ω → ℝ) (v : ℕ → ι → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (∑ k ∈ Finset.range n, (lin J (a k) (Δ k) ω - quad J (a k) (v k) ω / 2))

variable {a : ℕ → ι → Ω → ℝ}

theorem dens_zero (ω : Ω) : dens J a Δ v 0 ω = 1 := by simp [dens]

theorem dens_succ (n : ℕ) (ω : Ω) : dens J a Δ v (n + 1) ω =
    dens J a Δ v n ω * Real.exp (lin J (a n) (Δ n) ω - quad J (a n) (v n) ω / 2) := by
  rw [dens, Finset.sum_range_succ, Real.exp_add, dens]

theorem dens_pos (n : ℕ) (ω : Ω) : 0 < dens J a Δ v n ω := Real.exp_pos _

theorem dens_congr {b : ℕ → ι → Ω → ℝ} {n : ℕ} (h : ∀ k < n, ∀ z ω, a k z ω = b k z ω) (ω : Ω) :
    dens J a Δ v n ω = dens J b Δ v n ω := by
  unfold dens
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [lin, quad, h k (Finset.mem_range.1 hk)]

omit [IsProbabilityMeasure P] in
theorem IsNoise.dens_adapted (h : IsNoise F P J Δ v) (ha : ∀ k z, Measurable[F k] (a k z)) (n : ℕ) :
    Measurable[F n] (dens J a Δ v n) := by
  induction n with
  | zero =>
    have : dens J a Δ v 0 = fun _ => 1 := funext dens_zero
    rw [this]
    exact measurable_const
  | succ n ih =>
    have : dens J a Δ v (n + 1) = fun ω =>
        dens J a Δ v n ω * Real.exp (lin J (a n) (Δ n) ω - quad J (a n) (v n) ω / 2) :=
      funext (dens_succ n)
    rw [this]
    refine (ih.mono (h.mono n.le_succ) le_rfl).mul (Real.measurable_exp.comp ?_)
    exact (h.lin_adapted (ha n)).sub
      (((measurable_quad (ha n)).mono (h.mono n.le_succ) le_rfl).div_const 2)

theorem IsNoise.memLp_dens (h : IsNoise F P J Δ v) (ha : ∀ k z, Measurable[F k] (a k z))
    (hb : ∀ k, ∃ B : ℝ, ∀ ω, quad J (a k) (v k) ω ≤ B) (n : ℕ) : MemLp (dens J a Δ v n) 2 P := by
  have hm := fun n => (h.dens_adapted ha n)
  refine (memLp_two_iff_integrable_sq ((hm n).mono (h.step n).le le_rfl).aestronglyMeasurable).2 ?_
  induction n with
  | zero => simp [dens_zero]
  | succ n ih =>
    obtain ⟨B, hB⟩ := hb n
    have := ((h.step n).dens_sq (ha n) hB (H := fun ω => dens J a Δ v n ω ^ 2)
      ((hm n).pow_const 2) ih).1
    simpa only [dens_succ, mul_pow] using this

/-- The exponential densities form a martingale: only the earlier steps matter against a bounded
factor of the past. -/
theorem IsNoise.integral_mul_dens (h : IsNoise F P J Δ v) (ha : ∀ k z, Measurable[F k] (a k z))
    (hb : ∀ k, ∃ B : ℝ, ∀ ω, quad J (a k) (v k) ω ≤ B) {j n : ℕ} (hjn : j ≤ n) {H : Ω → ℝ}
    (hH : Measurable[F j] H) (hHb : ∃ C : ℝ, ∀ ω, |H ω| ≤ C) :
    ∫ ω, H ω * dens J a Δ v n ω ∂P = ∫ ω, H ω * dens J a Δ v j ω ∂P := by
  induction n, hjn using Nat.le_induction with
  | base => rfl
  | succ n hjn ih =>
    rw [← ih]
    obtain ⟨B, hB⟩ := hb n
    obtain ⟨C, hC⟩ := hHb
    have hHn : Measurable[F n] H := hH.mono (h.mono hjn) le_rfl
    have hi : Integrable (fun ω => H ω * dens J a Δ v n ω) P :=
      ((h.memLp_dens ha hb n).integrable one_le_two).bdd_mul (c := C)
        (hHn.mono (h.step n).le le_rfl).aestronglyMeasurable (ae_of_all _ hC)
    have := ((h.step n).dens (ha n) hB (H := fun ω => H ω * dens J a Δ v n ω)
      (hHn.mul (h.dens_adapted ha n)) hi).2
    simpa only [dens_succ, mul_assoc] using this

theorem IsNoise.integral_dens (h : IsNoise F P J Δ v) (ha : ∀ k z, Measurable[F k] (a k z))
    (hb : ∀ k, ∃ B : ℝ, ∀ ω, quad J (a k) (v k) ω ≤ B) (n : ℕ) :
    ∫ ω, dens J a Δ v n ω ∂P = 1 := by
  have := h.integral_mul_dens ha hb (Nat.zero_le n) (H := fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩
  simpa [dens_zero] using this

end StepDensity

end ConditionalDriftTestPower
