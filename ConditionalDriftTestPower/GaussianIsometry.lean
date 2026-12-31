/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A Hilbert space of Gaussian variables

Every real Hilbert space embeds isometrically into the square-integrable functions of some
probability space, with every image a centered Gaussian variable.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

theorem inner_toLp_toLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem norm_sq_toLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 2 P) : ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_toLp]
  simp [sq]

/-- Laws of centered Gaussian variables pass to limits in mean square. -/
theorem gaussian_law_of_tendsto_Lp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → Lp ℝ 2 P}
    {Y : Lp ℝ 2 P} (hX : ∀ i, P.map (X i) = gaussianReal 0 (‖X i‖₊ ^ 2))
    (h : Tendsto X l (𝓝 Y)) : P.map Y = gaussianReal 0 (‖Y‖₊ ^ 2) := by
  have hm : ∀ Z : Lp ℝ 2 P, AEMeasurable Z P := fun Z => (Lp.aestronglyMeasurable Z).aemeasurable
  have hY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff (hm Y)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun u => ?_)
  have hint : ∀ (Z : Lp ℝ 2 P), Integrable (fun ω => Complex.exp (u * Z ω * Complex.I)) P := by
    intro Z
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)
    · exact ((Complex.continuous_exp.comp (by fun_prop :
        Continuous fun x : ℝ => (u * x * Complex.I : ℂ))).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable Z))
    · have := Complex.norm_exp_ofReal_mul_I (u * Z ω)
      push_cast at this
      exact this.le
  have hcf : ∀ Z : Lp ℝ 2 P, charFun (P.map Z) u = ∫ ω, Complex.exp (u * Z ω * Complex.I) ∂P := by
    intro Z
    rw [charFun_apply_real, integral_map (hm Z)]
    fun_prop
  have key : Tendsto (fun i => charFun (P.map (X i)) u) l (𝓝 (charFun (P.map Y) u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ i, ‖charFun (P.map (X i)) u - charFun (P.map Y) u‖ ≤ |u| * ‖X i - Y‖ := by
      intro i
      rw [hcf, hcf, ← integral_sub (hint _) (hint _)]
      have hL1 : Integrable (fun ω => |X i ω - Y ω|) P :=
        (((Lp.memLp (X i)).sub (Lp.memLp Y)).integrable one_le_two).abs
      calc ‖∫ ω, (Complex.exp (u * X i ω * Complex.I) - Complex.exp (u * Y ω * Complex.I)) ∂P‖
          ≤ ∫ ω, |u| * |X i ω - Y ω| ∂P := by
            refine norm_integral_le_of_norm_le (hL1.const_mul _) (ae_of_all _ fun ω => ?_)
            have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * X i ω - u * Y ω)
            have h2 : Complex.exp (u * X i ω * Complex.I) - Complex.exp (u * Y ω * Complex.I)
              = Complex.exp (((u * Y ω : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (Complex.I * ((u * X i ω - u * Y ω : ℝ) : ℂ)) - 1) := by
              rw [mul_sub, ← Complex.exp_add, mul_one]
              push_cast
              ring_nf
            rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            refine h1.trans ?_
            rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = |u| * ∫ ω, |X i ω - Y ω| ∂P := integral_const_mul _ _
        _ ≤ |u| * ‖X i - Y‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u)
            have h3 : eLpNorm (X i - Y : Lp ℝ 2 P) 1 P ≤ eLpNorm (X i - Y : Lp ℝ 2 P) 2 P :=
              eLpNorm_le_eLpNorm_of_exponent_le one_le_two
            have h4 : ∫ ω, |X i ω - Y ω| ∂P = (eLpNorm (X i - Y : Lp ℝ 2 P) 1 P).toReal := by
              rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _),
                ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (X i) Y] with ω hω
              rw [hω]; rfl
            rw [h4, Lp.norm_def]
            exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h3
    have h0 : Tendsto (fun i => |u| * ‖X i - Y‖) l (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 h).const_mul |u|
      simpa using this
    exact squeeze_zero (fun _ => norm_nonneg _) hle h0
  have key2 : Tendsto (fun i => charFun (P.map (X i)) u) l
      (𝓝 (charFun (gaussianReal 0 (‖Y‖₊ ^ 2)) u)) := by
    simp only [hX, charFun_gaussianReal]
    have hn : Tendsto (fun i => ‖X i‖) l (𝓝 ‖Y‖) := h.norm
    have hc : Continuous fun x : ℝ => Complex.exp ((u : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
      ((x ^ 2 : ℝ) : ℂ) * u ^ 2 / 2) := by fun_prop
    have := (hc.tendsto ‖Y‖).comp hn
    simpa [Function.comp_def] using this
  exact tendsto_nhds_unique key key2

/-- For every real Hilbert space there is a linear isometry into a space of centered Gaussian
variables. -/
theorem exists_gaussian_isometry (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : H →ₗᵢ[ℝ] Lp ℝ 2 P),
      ∀ h, P.map (W h) = gaussianReal 0 (‖h‖₊ ^ 2) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  let P : Measure (w → ℝ) := Measure.infinitePi fun _ : w => gaussianReal 0 1
  have mp : ∀ i : w, MeasurePreserving (fun ω : w → ℝ => ω i) P (gaussianReal 0 1) := fun i =>
    measurePreserving_eval_infinitePi (fun _ : w => gaussianReal 0 1) i
  have ind : iIndepFun (fun (i : w) (ω : w → ℝ) => ω i) P :=
    iIndepFun_infinitePi (P := fun _ : w => gaussianReal 0 1) (X := fun _ x => x)
      (fun _ => measurable_id)
  have mem : ∀ i : w, MemLp (fun ω : w → ℝ => ω i) 2 P := fun i =>
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (mp i)
  have hG : ∀ i : w, HasGaussianLaw (fun ω : w → ℝ => ω i) P := fun i =>
    ⟨(mp i).aemeasurable, by rw [(mp i).map_eq]; infer_instance⟩
  have mean : ∀ i : w, ∫ ω, ω i ∂P = 0 := fun i => by
    have h2 := integral_map (mp i).aemeasurable (f := id) (by fun_prop)
    rw [(mp i).map_eq] at h2
    simpa using h2.symm
  have second : ∀ i : w, ∫ ω, ω i * ω i ∂P = 1 := fun i => by
    have h2 := integral_map (mp i).aemeasurable (f := fun x : ℝ => x * x) (by fun_prop)
    rw [(mp i).map_eq] at h2
    rw [← h2]
    have h3 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at h3
    simpa [sq] using h3
  have ortho : Orthonormal ℝ fun i : w => (mem i).toLp _ := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have := norm_sq_toLp (mem i)
      simp only [sq] at this
      rw [second i] at this
      nlinarith [norm_nonneg ((mem i).toLp _)]
    · show ⟪(mem i).toLp _, (mem j).toLp _⟫ = 0
      rw [inner_toLp_toLp]
      have := (ind.indepFun hij).integral_mul_eq_mul_integral
        (mem i).aestronglyMeasurable (mem j).aestronglyMeasurable
      simpa [mean] using this
  let W : H →ₗᵢ[ℝ] Lp ℝ 2 P :=
    ortho.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  refine ⟨w → ℝ, inferInstance, P, inferInstance, W, fun h => ?_⟩
  have hs : HasSum (fun i : w => (b.repr h i) • (mem i).toLp _) (W h) :=
    ortho.orthogonalFamily.hasSum_linearIsometry (b.repr h)
  have := gaussian_law_of_tendsto_Lp (P := P) (Y := W h) ?_ hs
  · rwa [show ‖W h‖₊ = ‖h‖₊ from W.nnnorm_map h] at this
  intro F
  set S : Lp ℝ 2 P := ∑ i ∈ F, (b.repr h i) • (mem i).toLp _ with hS
  have hae : S =ᵐ[P] fun ω => ∑ i ∈ F, (b.repr h i) * ω i := by
    have h1 : S =ᵐ[P] ∑ i ∈ F, ⇑((b.repr h i) • (mem i).toLp _) := Lp.coeFn_finsetSum _ _
    have h2 : ∀ᵐ ω ∂P, ∀ i ∈ F, ((b.repr h i) • (mem i).toLp _ : Lp ℝ 2 P) ω =
        (b.repr h i) * ω i := by
      refine (ae_ball_iff F.countable_toSet).2 fun i _ => ?_
      filter_upwards [Lp.coeFn_smul (b.repr h i) ((mem i).toLp _), (mem i).coeFn_toLp] with ω h3 h4
      rw [h3, Pi.smul_apply, h4, smul_eq_mul]
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => h4 i hi
  have hgp : IsGaussianProcess (fun (i : w) (ω : w → ℝ) => ω i) P := by
    refine ⟨fun I => ?_⟩
    have := iIndepFun.hasGaussianLaw (X := fun (i : I) (ω : w → ℝ) => ω i.1)
      (fun i => hG i.1) (ind.precomp Subtype.val_injective)
    exact this
  have hSG : HasGaussianLaw S P := by
    have h1 := (hgp.smul (fun i => b.repr h i)).hasGaussianLaw_fun_sum (I := F)
    exact h1.congr (by filter_upwards [hae] with ω hω; rw [hω]; simp)
  rw [hSG.map_eq_gaussianReal]
  have hmean : ∫ ω, S ω ∂P = 0 := by
    rw [integral_congr_ae hae, integral_finsetSum]
    · simp [integral_const_mul, mean]
    · exact fun i _ => ((mem i).integrable one_le_two).const_mul _
  rw [hmean]
  congr 1
  rw [variance_eq_integral (Lp.aestronglyMeasurable S).aemeasurable, hmean]
  have h5 := norm_sq_toLp (Lp.memLp S)
  rw [Lp.toLp_coeFn] at h5
  simp only [sub_zero]
  rw [← h5]
  ext
  simp

end ConditionalDriftTestPower
