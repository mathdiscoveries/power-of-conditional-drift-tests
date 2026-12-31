/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.HedgeFields
public import ConditionalDriftTestPower.HedgeTrig

/-!
# Approximation of functions of the paths by constants plus integrals of step fields
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory ProbabilityTheory Filter Topology StepDensity
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞}

open Classical in
/-- The coefficients on a grid of a linear combination of path values. -/
noncomputable def timeCoef (T : Finset ((Score × Channel lam) × Set.Icc (0 : ℝ) 1))
    (θ : (Score × Channel lam) × Set.Icc (0 : ℝ) 1 → ℝ) (p : Grid) (k : ℕ)
    (z : Score × Channel lam) : ℝ :=
  ∑ i ∈ T, if i.1 = z ∧ tm p k < i.2 then θ i else 0

theorem abs_timeCoef_le (T : Finset ((Score × Channel lam) × Set.Icc (0 : ℝ) 1))
    (θ : (Score × Channel lam) × Set.Icc (0 : ℝ) 1 → ℝ) (p : Grid) (k : ℕ)
    (z : Score × Channel lam) : |timeCoef T θ p k z| ≤ ∑ i ∈ T, |θ i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · exact le_rfl
  · simp

theorem sum_timeCoef [DecidableEq (Score × Channel lam)]
    (T : Finset ((Score × Channel lam) × Set.Icc (0 : ℝ) 1))
    (θ : (Score × Channel lam) × Set.Icc (0 : ℝ) 1 → ℝ) (p : Grid)
    (hp : ∀ i ∈ T, ∃ m, p.time m = i.2) (ω : S.Ω)
    (h0 : ∀ z ∈ T.image Prod.fst, S.path lam z.1 z.2 0 ω = 0) :
    ∑ k ∈ Finset.range p.size, lin (T.image Prod.fst) (fun z _ => timeCoef T θ p k z)
      (dW S lam p k) ω = ∑ i ∈ T, θ i * S.path lam i.1.1 i.1.2 i.2 ω := by
  have e1 : ∀ k, lin (T.image Prod.fst) (fun z _ => timeCoef T θ p k z) (dW S lam p k) ω =
      ∑ i ∈ T, θ i * ((if tm p k < i.2 then (1 : ℝ) else 0) * dW S lam p k i.1 ω) := by
    intro k
    simp only [lin, timeCoef, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i.1]
    · by_cases h : tm p k < i.2 <;> simp [h]
    · intro z _ hz
      simp [Ne.symm hz]
    · exact fun h => absurd (Finset.mem_image_of_mem _ hi) h
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum]
  congr 1
  obtain ⟨m, hm⟩ := hp i hi
  have h2 := sum_before p (fun t => S.path lam i.1.1 i.1.2 t ω) m
  rw [h0 i.1 (Finset.mem_image_of_mem _ hi), sub_zero, hm] at h2
  rw [← h2, Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dW, pathIncr, tm_castSucc, tm_succ]

/-- Cosines of linear combinations of path values are approximated by constants plus integrals of
step fields. -/
theorem cos_approx (T : Finset ((Score × Channel lam) × Set.Icc (0 : ℝ) 1))
    (θ : (Score × Channel lam) × Set.Icc (0 : ℝ) 1 → ℝ) (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ repSpace S lam,
      ∫ ω, (Real.cos (∑ i ∈ T, θ i * S.path lam i.1.1 i.1.2 i.2 ω + φ) - f ω) ^ 2 ∂S.P ≤ ε := by
  classical
  set J := T.image Prod.fst with hJ
  set Θ := ∑ i ∈ T, |θ i| with hΘ
  choose C hC0 hC using fun j : ℕ => clock_sub_le lam j
  set K := ∑ z ∈ J, Θ ^ 2 * C z.2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (hC0 _)
  set η := min (1 / (K + 1)) (ε / (K ^ 2 + 1)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : K * η ≤ 1 := by
    have : K * η ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hK0
    refine this.trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hη2 : K ^ 2 * η ≤ ε := by
    have : K ^ 2 * η ≤ K ^ 2 * (ε / (K ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
    refine this.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg K]
  obtain ⟨p, hp, hmesh⟩ := exists_grid_mesh (T.image fun i => (i.2 : ℝ)) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact i.2.2) hη0
  have hp' : ∀ i ∈ T, ∃ m, p.time m = i.2 := fun i hi => hp _ (Finset.mem_image_of_mem _ hi)
  have hN := isNoise S lam p J
  obtain ⟨c, β, hm, hb, -, he⟩ := cos_rep hN (timeCoef T θ p) φ p.size
  refine ⟨fun ω => c + (ofSeq J β hm hb).integral ω, ⟨c, p, _, fun _ => rfl⟩, ?_⟩
  have hae : ∀ᵐ ω ∂S.P, ∀ z ∈ J, S.path lam z.1 z.2 0 ω = 0 :=
    (ae_ball_iff J.countable_toSet).2 fun z _ => path_zero_ae S lam z.1 z.2
  have e : ∫ ω, (Real.cos (∑ i ∈ T, θ i * S.path lam i.1.1 i.1.2 i.2 ω + φ) -
      (c + (ofSeq J β hm hb).integral ω)) ^ 2 ∂S.P =
      ∫ ω, (Real.cos (∑ k ∈ Finset.range p.size, lin J (fun z _ => timeCoef T θ p k z)
        (dW S lam p k) ω + φ) -
        (c + ∑ k ∈ Finset.range p.size, lin J (β k) (dW S lam p k) ω)) ^ 2 ∂S.P := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [ofSeq_integral, sum_timeCoef T θ p hp' ω hω]
  rw [e]
  refine he.trans ?_
  have hq : ∀ k, cquad J (timeCoef T θ p) (dA lam p) k ≤ K * (tm p (k + 1) - tm p k) := by
    intro k
    rw [cquad, hK, Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [coe_dA, mul_assoc]
    refine mul_le_mul ?_ (hC z.2 _ _ (tm_mem p k).1 (tm_mono p k.le_succ) (tm_mem p _).2) ?_
      (sq_nonneg _)
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_timeCoef_le T θ p k z) 2
    · rw [← coe_dA]
      exact NNReal.coe_nonneg _
  have hstep : ∀ k ∈ Finset.range p.size, tm p (k + 1) - tm p k ≤ η := fun k hk => by
    have := hmesh ⟨k, Finset.mem_range.1 hk⟩
    rwa [← tm_succ, ← tm_castSucc] at this
  calc ∑ k ∈ Finset.range p.size, (Real.exp (cquad J (timeCoef T θ p) (dA lam p) k) - 1 -
        cquad J (timeCoef T θ p) (dA lam p) k)
      ≤ ∑ k ∈ Finset.range p.size, K ^ 2 * η * (tm p (k + 1) - tm p k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h0 := cquad_nonneg (J := J) (v := dA lam p) (timeCoef T θ p) k
        have h1 := hq k
        have h2 : K * (tm p (k + 1) - tm p k) ≤ K * η := mul_le_mul_of_nonneg_left (hstep k hk) hK0
        have h3 := Real.abs_exp_sub_one_sub_id_le (x := cquad J (timeCoef T θ p) (dA lam p) k)
          (by rw [abs_of_nonneg h0]; linarith)
        refine (le_abs_self _).trans (h3.trans ?_)
        calc cquad J (timeCoef T θ p) (dA lam p) k ^ 2
            ≤ (K * η) * (K * (tm p (k + 1) - tm p k)) := by
              rw [sq]
              exact mul_le_mul (h1.trans h2) h1 h0 (by positivity)
          _ = _ := by ring
    _ = K ^ 2 * η := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (tm p), tm_size, tm_zero]
        ring
    _ ≤ ε := hη2

theorem memLp_repSpace {f : S.Ω → ℝ} (hf : f ∈ repSpace S lam) : MemLp f 2 S.P := by
  obtain ⟨c, p, v, h⟩ := hf
  rw [show f = fun ω => c + v.integral ω from funext h]
  exact (memLp_const c).add (memLp_integral v)

/-- Every square-integrable function of the paths is close in `L²` to a constant plus the integral of
a step field. -/
theorem rep_dense {D : S.Ω → ℝ} (hD : Measurable[S.pathSigma lam] D) (hi : MemLp D 2 S.P) {ε : ℝ}
    (hε : 0 < ε) : ∃ (c : ℝ) (p : Grid) (v : StepField S lam p),
      ∫ ω, (D ω - (c + v.integral ω)) ^ 2 ∂S.P ≤ ε := by
  have horth : ∀ g : S.Ω → ℝ, MemLp g 2 S.P →
      (∀ f ∈ repSpace S lam, ∫ ω, g ω * f ω ∂S.P = 0) → ∫ ω, g ω * D ω ∂S.P = 0 := by
    intro g hg hgo
    refine orth_past (x := 1) hg (fun T θ φ => ?_) hD hi
    have hcL : MemLp (fun ω => Real.cos (∑ i ∈ T, θ i * S.path lam i.1.1 i.1.2 i.2 ω + φ)) 2 S.P :=
      MemLp.of_bound ((measurable_cylinder (cylinder_cos T θ φ)).mono (pastPaths_le S lam 1)
        le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω => Real.abs_cos_le_one _)
    refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hA : 0 ≤ ∫ ω, g ω ^ 2 ∂S.P := integral_nonneg fun ω => sq_nonneg _
    obtain ⟨f, hf, hfe⟩ := cos_approx (S := S) T θ φ
      (ε := δ / (∫ ω, g ω ^ 2 ∂S.P + 1)) (by positivity)
    have hfL := memLp_repSpace hf
    have e : ∫ ω, g ω * Real.cos (∑ i ∈ T, θ i * S.path lam i.1.1 i.1.2 i.2 ω + φ) ∂S.P =
        ∫ ω, g ω * (Real.cos (∑ i ∈ T, θ i * S.path lam i.1.1 i.1.2 i.2 ω + φ) - f ω) ∂S.P := by
      simp only [mul_sub]
      rw [integral_sub (int_mul hg hcL) (int_mul hg hfL), hgo f hf, sub_zero]
    rw [e, zero_add]
    refine (integral_mul_sq_le hg (hcL.sub hfL)).trans ?_
    refine (mul_le_mul_of_nonneg_left hfe hA).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨f, ⟨c, p, v, hf⟩, h⟩ := approx_of_orth (repSpace S lam) (fun f hf => memLp_repSpace hf) hi
    horth hε
  refine ⟨c, p, v, ?_⟩
  simpa only [hf] using h

end Hedge

end ConditionalDriftTestPower
