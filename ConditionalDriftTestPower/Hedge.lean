/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.StepDensity
public import ConditionalDriftTestPower.HedgeCompare
public import ConditionalDriftTestPower.HedgeFeasible
public import ConditionalDriftTestPower.HedgeDual

/-!
# Trading gains that approximate a feasible Gaussian test from above

For `ζ ≥ 0` and each `ε > 0` some trading gain after costs, added to `α`, falls short of a given
test that is feasible at level `α` by an amount of mean square at most `ε`.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞}

namespace Hedge

open StepDensity

/-- For `ζ ≥ 0`, a test that is feasible at level `α` has integral at most `α` against every
square-integrable function of the paths with mean one that is bounded below by a positive constant
and has nonpositive product with every gain. -/
theorem integral_le_of_separating {α ζ : ℝ} (hζ : 0 ≤ ζ) {f : S.Ω → ℝ}
    (hf : S.IsFeasible α ζ lam f) {D : S.Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hDm : Measurable[S.pathSigma lam] D) (hD : MemLp D 2 S.P) (hDδ : ∀ᵐ ω ∂S.P, δ ≤ D ω)
    (hD1 : ∫ ω, D ω ∂S.P = 1)
    (hK : ∀ g : SimpleField S lam, ∫ ω, D ω * gain ζ g ω ∂S.P ≤ 0) :
    ∫ ω, f ω * D ω ∂S.P ≤ α := by
  by_contra hcon
  set γ := ∫ ω, f ω * D ω ∂S.P - α with hγ
  have hγ0 : 0 < γ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨R, η, ε, hR, hη, hη1, hε, h1, h2⟩ := exists_constants hδ hγ0
    (integral_nonneg fun ω => sq_nonneg (D ω) : 0 ≤ ∫ ω, D ω ^ 2 ∂S.P)
  obtain ⟨c, p₀, v₀, hv₀⟩ := rep_dense hDm hD hε
  obtain ⟨q, h, hq⟩ := exists_fine v₀ (κ := η * δ ^ 2 / 4) (by positivity)
  let K : Cut (Score × Channel lam) :=
    { δ := δ, η := η, R := R, A := {z | z.1 = .price}, c := fun z => driftBound ζ lam z.2
      δ_pos := hδ, η_pos := hη, η_le := hη1, R_pos := hR
      c_nonneg := fun z => driftBound_nonneg hζ lam z.2 }
  have hN := isNoise S lam q v₀.supp
  obtain ⟨C, -, hC⟩ := ext_bdd (refine v₀ h)
  have hrep : ∫ ω, (D ω - (c + ∑ k ∈ Finset.range q.size,
      lin v₀.supp (ext (refine v₀ h) k) (dW S lam q k) ω)) ^ 2 ∂S.P ≤ ε := by
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))) hv₀
    have e := integral_eq (refine v₀ h) (J := v₀.supp) subset_rfl ω
    rw [refine_integral] at e
    simp only [e]
  have hDq : Measurable[S.pastPaths lam (tm q q.size)] D := by
    rw [tm_size]
    exact hDm
  have hDz : S.P[D | S.pastPaths lam (tm q 0)] =ᵐ[S.P] fun _ => 1 := by
    rw [tm_zero]
    exact cond_zero hD hD1
  have hmain := compare (K := K) hN q.size (D := D) hDq hD hDδ hDz
    (fun k hk z _ hz g hg hgb => by
      obtain ⟨a, j⟩ := z
      obtain rfl : a = .price := hz
      exact drift_ext hD hK hk j hg hgb)
    (measurable_ext (refine v₀ h))
    (fun k z => MemLp.of_bound ((measurable_ext _ k z).mono (pastPaths_le S lam _)
      le_rfl).aestronglyMeasurable C (ae_of_all _ (hC k z)))
    hq c hrep (hf.1.mono (pathSigma_le S lam) le_rfl) hf.2.1
  have hfe := feasible_dens hζ hf (J := v₀.supp) (p := q)
    (a := aa (fun k => S.pastPaths lam (tm q k)) S.P v₀.supp (dW S lam q) (dA lam q) D K)
    (measurable_aa hN) aa_bdd (fun k z hz hA ω => abs_aa_le (K := K) hz hA ω)
  have hK1 : K.R = R := rfl
  have hK2 : K.η = η := rfl
  have hK3 : K.δ = δ := rfl
  rw [hK1, hK2, hK3] at hmain
  linarith

end Hedge

/-- For `ζ ≥ 0`, a test that is feasible at level `α` exceeds `α` plus the gain after costs of some
simple field only by an amount that is small in mean square. -/
theorem exists_hedge {α ζ : ℝ} (hζ : 0 ≤ ζ) {f : S.Ω → ℝ} (hf : S.IsFeasible α ζ lam f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : SimpleField S lam,
      ∫ ω, max (f ω - α - (g.integral .price ω - g.cost ζ ω)) 0 ^ 2 ∂S.P ≤ ε := by
  have hfm : AEStronglyMeasurable f S.P :=
    (hf.1.mono (pathSigma_le S lam) le_rfl).aestronglyMeasurable
  have hfi : MemLp f 2 S.P := MemLp.of_bound hfm 1 (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (hf.2.1 ω).1]; exact (hf.2.1 ω).2)
  rcases Hedge.hedge_or_density (lam := lam) hζ (h := fun ω => f ω - α) (hf.1.sub_const α)
    (hfi.sub (memLp_const α)) hε with h | ⟨D, δ, hδ, hDm, hD, hDδ, hD1, hρ, hK⟩
  · exact h
  · exfalso
    have h1 := Hedge.integral_le_of_separating hζ hf hδ hDm hD hDδ hD1 hK
    have h2 : ∫ ω, D ω * (f ω - α) ∂S.P = ∫ ω, f ω * D ω ∂S.P - α := by
      have : (fun ω => D ω * (f ω - α)) = fun ω => f ω * D ω - α * D ω := funext fun ω => by ring
      rw [this, integral_sub (Hedge.int_mul hfi hD) ((hD.integrable one_le_two).const_mul _),
        integral_const_mul, hD1, mul_one]
    rw [h2] at hρ
    linarith

/-- Every `[0, 1]`-valued measurable function of the paths is approximated in mean by `[0,
1]`-valued bounded continuous functions of finitely many path values. -/
theorem exists_cylinder {f : S.Ω → ℝ} (hf : Measurable[S.pathSigma lam] f)
    (h01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ f₀ : S.Ω → ℝ, S.IsPastCylinder lam 1 f₀ ∧ (∀ ω, 0 ≤ f₀ ω ∧ f₀ ω ≤ 1) ∧
      ∫ ω, |f₀ ω - f ω| ∂S.P ≤ ε := by
  obtain ⟨f₀, h1, h2, h3⟩ := Hedge.approx_cylinder (S := S) (lam := lam) (x := 1) zero_le_one
    (h := f) hf h01 (ε := ε ^ 2) (by positivity)
  refine ⟨f₀, h1, h2, ?_⟩
  have m1 : MemLp f 2 S.P := MemLp.of_bound
    (hf.mono (pathSigma_le S lam) le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (h01 ω).1]; exact (h01 ω).2)
  have m2 : MemLp f₀ 2 S.P := MemLp.of_bound
    ((StepDensity.measurable_cylinder h1).mono (StepDensity.pastPaths_le S lam 1)
      le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (h2 ω).1]; exact (h2 ω).2)
  have hi : Integrable (fun ω => (f ω - f₀ ω) ^ 2) S.P := (m1.sub m2).integrable_sq
  calc ∫ ω, |f₀ ω - f ω| ∂S.P
      ≤ ∫ ω, ((f ω - f₀ ω) ^ 2 * (1 / (2 * ε)) + ε / 2) ∂S.P := by
        refine integral_mono ((m2.sub m1).integrable one_le_two).abs
          ((hi.mul_const _).fun_add (integrable_const _)) fun ω => ?_
        have h4 : 0 ≤ (|f₀ ω - f ω| - ε) ^ 2 * (1 / (2 * ε)) := by positivity
        have h5 : (f ω - f₀ ω) ^ 2 = |f₀ ω - f ω| ^ 2 := by rw [sq_abs]; ring
        have h6 : (|f₀ ω - f ω| - ε) ^ 2 * (1 / (2 * ε)) =
            |f₀ ω - f ω| ^ 2 * (1 / (2 * ε)) + ε / 2 - |f₀ ω - f ω| := by
          field_simp
          ring
        simp only [h5]
        linarith
    _ = (∫ ω, (f ω - f₀ ω) ^ 2 ∂S.P) * (1 / (2 * ε)) + ε / 2 := by
        rw [integral_add (hi.mul_const _) (integrable_const _), integral_mul_const]
        simp
    _ ≤ ε ^ 2 * (1 / (2 * ε)) + ε / 2 := by gcongr
    _ = ε := by field_simp; norm_num

end ConditionalDriftTestPower
