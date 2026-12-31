/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.HedgeRep

/-!
# From cylinder coefficients to coefficients measurable in the past
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory ProbabilityTheory Filter Topology StepDensity
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {p : Grid}

/-- A bounded function of the past is an almost sure limit of cylinder functions with the same
bound. -/
theorem approx_seq {x C : ℝ} {h : S.Ω → ℝ} (hh : Measurable[S.pastPaths lam x] h)
    (hC : ∀ ω, |h ω| ≤ C) :
    ∃ g : ℕ → S.Ω → ℝ, (∀ n, S.IsPastCylinder lam x (g n)) ∧ (∀ n ω, |g n ω| ≤ C) ∧
      ∀ᵐ ω ∂S.P, Tendsto (fun n => g n ω) atTop (𝓝 (h ω)) := by
  have hne : Nonempty S.Ω := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have h1 : S.P Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.2 hcon, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ω₀)
  choose g hg hgb hge using fun n : ℕ => approx_cylinder (S := S) (lam := lam) (x := x) (a := -C)
    (b := C) (by linarith) hh (fun ω => abs_le.1 (hC ω)) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hhm : AEStronglyMeasurable h S.P := (hh.mono (pastPaths_le S lam x) le_rfl).aestronglyMeasurable
  have hgm : ∀ n, AEStronglyMeasurable (g n) S.P := fun n =>
    ((measurable_cylinder (hg n)).mono (pastPaths_le S lam x) le_rfl).aestronglyMeasurable
  have hL : ∀ n, MemLp (fun ω => g n ω - h ω) 2 S.P := fun n =>
    (MemLp.of_bound (hgm n) C (ae_of_all _ fun ω => abs_le.2 (hgb n ω))).sub
      (MemLp.of_bound hhm C (ae_of_all _ hC))
  have ht : Tendsto (fun n => eLpNorm (fun ω => g n ω - h ω) 2 S.P) atTop (𝓝 0) := by
    have h1 : ∀ n, eLpNorm (fun ω => g n ω - h ω) 2 S.P ≤ ENNReal.ofReal √(1 / ((n : ℝ) + 1)) := by
      intro n
      rw [(hL n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.sqrt_eq_rpow]
      have h2 : ∫ ω, ‖g n ω - h ω‖ ^ (2 : ℝ≥0∞).toReal ∂S.P ≤ 1 / ((n : ℝ) + 1) := by
        refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))) (hge n)
        simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
        ring
      simpa using Real.rpow_le_rpow (integral_nonneg fun ω => by positivity) h2
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal √(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
      simp only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] at this
      exact this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) h1
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := g) (g := h) two_ne_zero
    ht).exists_seq_tendsto_ae
  exact ⟨fun n => g (ns n), fun n => hg _, fun n ω => abs_le.2 (hgb _ ω), hns⟩

open Classical in
/-- The simple field on a grid with prescribed cylinder coefficients on the channels of `J` with
kind `a`. -/
noncomputable def simp' (J : Finset (Score × Channel lam)) (a : Score)
    (g : ℕ → Score × Channel lam → S.Ω → ℝ)
    (hg : ∀ k z, S.IsPastCylinder lam (tm p k) (g k z)) : SimpleField S lam where
  size := p.size
  time := p.time
  time_zero := p.time_zero
  time_last := p.time_last
  time_strictMono := p.time_strictMono
  supp := J.image Prod.snd
  coeff := fun i j ω => if (a, j) ∈ J then g i (a, j) ω else 0
  coeff_past := fun i j => by
    by_cases h : (a, j) ∈ J
    · simp only [h, ite_true]
      rw [← tm_castSucc]
      exact hg i (a, j)
    · simp only [h, ite_false]
      exact isPastCylinder_const S lam _ 0

theorem sum_score (J : Finset (Score × Channel lam)) [DecidableEq (Channel lam)]
    (f : Score × Channel lam → ℝ) (hf : ∀ z ∉ J, f z = 0) :
    ∑ j ∈ J.image Prod.snd, f (.price, j) + ∑ j ∈ J.image Prod.snd, f (.orth, j) =
      ∑ z ∈ J, f z := by
  classical
  have h1 : J ⊆ (Finset.univ : Finset Score) ×ˢ J.image Prod.snd := fun z hz =>
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩
  rw [Finset.sum_subset h1 fun z _ hz => hf z hz, Finset.sum_product]
  have h2 : (Finset.univ : Finset Score) = {.price, .orth} := rfl
  rw [h2, Finset.sum_pair (by simp)]

open Classical in
theorem simp'_integral (J : Finset (Score × Channel lam)) (a : Score)
    (g : ℕ → Score × Channel lam → S.Ω → ℝ)
    (hg : ∀ k z, S.IsPastCylinder lam (tm p k) (g k z)) (ω : S.Ω) :
    (simp' (p := p) J a g hg).integral a ω = ∑ i : Fin p.size, ∑ j ∈ J.image Prod.snd,
      (if (a, j) ∈ J then g i (a, j) ω else 0) * dW S lam p i (a, j) ω := by
  simp only [dW, pathIncr, tm_castSucc, tm_succ]
  rfl

open Classical in
theorem simp'_energy (J : Finset (Score × Channel lam)) (a : Score)
    (g : ℕ → Score × Channel lam → S.Ω → ℝ)
    (hg : ∀ k z, S.IsPastCylinder lam (tm p k) (g k z)) (ω : S.Ω) :
    (simp' (p := p) J a g hg).energy ω = ∑ i : Fin p.size, ∑ j ∈ J.image Prod.snd,
      (if (a, j) ∈ J then g i (a, j) ω else 0) ^ 2 * (dA lam p i (a, j) : ℝ) := by
  simp only [coe_dA, tm_castSucc, tm_succ]
  rfl

open Classical in
theorem simp'_density (J : Finset (Score × Channel lam)) (g : ℕ → Score × Channel lam → S.Ω → ℝ)
    (hg : ∀ k z, S.IsPastCylinder lam (tm p k) (g k z)) (ω : S.Ω) :
    nullDensity (simp' (p := p) J .price g hg) (simp' (p := p) J .orth g hg) ω =
      dens J g (dW S lam p) (dA lam p) p.size ω := by
  have e1 : (simp' (p := p) J .price g hg).integral .price ω +
      (simp' (p := p) J .orth g hg).integral .orth ω =
      ∑ i : Fin p.size, lin J (g i) (dW S lam p i) ω := by
    rw [simp'_integral, simp'_integral, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_score J (fun z => (if z ∈ J then g i z ω else 0) * dW S lam p i z ω)
      (fun z hz => by simp [hz]), lin]
    exact Finset.sum_congr rfl fun z hz => by simp [hz]
  have e2 : (simp' (p := p) J .price g hg).energy ω + (simp' (p := p) J .orth g hg).energy ω =
      ∑ i : Fin p.size, quad J (g i) (dA lam p i) ω := by
    rw [simp'_energy, simp'_energy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_score J (fun z => (if z ∈ J then g i z ω else 0) ^ 2 * (dA lam p i z : ℝ))
      (fun z hz => by simp [hz]), quad]
    exact Finset.sum_congr rfl fun z hz => by simp [hz]
  rw [nullDensity, dens, e1, e2, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_range,
    Finset.sum_range]

/-- A feasible test has integral at most `α` against every exponential density with bounded
coefficients from the past whose price coefficients satisfy the drift bounds. -/
theorem feasible_dens {α ζ : ℝ} (hζ : 0 ≤ ζ) {f : S.Ω → ℝ} (hf : S.IsFeasible α ζ lam f)
    {J : Finset (Score × Channel lam)} {a : ℕ → Score × Channel lam → S.Ω → ℝ}
    (ham : ∀ k z, Measurable[S.pastPaths lam (tm p k)] (a k z))
    (hab : ∀ k z, ∃ C : ℝ, ∀ ω, |a k z ω| ≤ C)
    (hac : ∀ k, ∀ z ∈ J, z.1 = .price → ∀ ω, |a k z ω| ≤ driftBound ζ lam z.2) :
    ∫ ω, f ω * dens J a (dW S lam p) (dA lam p) p.size ω ∂S.P ≤ α := by
  classical
  have hex : ∀ k z, ∃ g : ℕ → S.Ω → ℝ, (∀ n, S.IsPastCylinder lam (tm p k) (g n)) ∧
      (z ∈ J → z.1 = .price → ∀ n ω, |g n ω| ≤ driftBound ζ lam z.2) ∧
      ∀ᵐ ω ∂S.P, Tendsto (fun n => g n ω) atTop (𝓝 (a k z ω)) := by
    intro k z
    by_cases h : z ∈ J ∧ z.1 = .price
    · obtain ⟨g, h1, h2, h3⟩ := approx_seq (ham k z) (hac k z h.1 h.2)
      exact ⟨g, h1, fun _ _ => h2, h3⟩
    · obtain ⟨C, hC⟩ := hab k z
      obtain ⟨g, h1, -, h3⟩ := approx_seq (ham k z) hC
      exact ⟨g, h1, fun h4 h5 => absurd ⟨h4, h5⟩ h, h3⟩
  choose g hg hgb hgt using hex
  have hfm : Measurable f := hf.1.mono (pathSigma_le S lam) le_rfl
  have hZ : ∀ n, ∫ ω, f ω * dens J (fun k z => g k z n) (dW S lam p) (dA lam p) p.size ω ∂S.P ≤ α ∧
      MemLp (dens J (fun k z => g k z n) (dW S lam p) (dA lam p) p.size) 2 S.P := by
    intro n
    have e := simp'_density (S := S) (p := p) J (fun k z => g k z n) (fun k z => hg k z n)
    constructor
    · simp only [← e]
      refine hf.2.2 _ _ fun i j _ ω => ?_
      simp only [simp']
      split_ifs with h
      · exact hgb i (.price, j) h rfl n ω
      · simpa using driftBound_nonneg hζ lam j
    · rw [← show _ = dens J (fun k z => g k z n) (dW S lam p) (dA lam p) p.size from funext e]
      exact memLp_nullDensity _ _
  have hα : 0 ≤ α := (integral_nonneg fun ω => mul_nonneg (hf.2.1 ω).1 (dens_pos _ ω).le).trans (hZ 0).1
  have hdm : ∀ b : ℕ → Score × Channel lam → S.Ω → ℝ,
      (∀ k z, Measurable[S.pastPaths lam (tm p k)] (b k z)) →
      Measurable fun ω => f ω * dens J b (dW S lam p) (dA lam p) p.size ω := fun b hb =>
    hfm.mul (((isNoise S lam p J).dens_adapted hb p.size).mono (pastPaths_le S lam _) le_rfl)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω => mul_nonneg (hf.2.1 ω).1 (dens_pos _ ω).le) (hdm a ham).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hα ?_
  have hgm : ∀ n k z, Measurable[S.pastPaths lam (tm p k)] (g k z n) := fun n k z =>
    measurable_cylinder (hg k z n)
  have hlim : ∀ᵐ ω ∂S.P, ENNReal.ofReal (f ω * dens J a (dW S lam p) (dA lam p) p.size ω) =
      liminf (fun n => ENNReal.ofReal
        (f ω * dens J (fun k z => g k z n) (dW S lam p) (dA lam p) p.size ω)) atTop := by
    have hall : ∀ᵐ ω ∂S.P, ∀ k, ∀ z ∈ J, Tendsto (fun n => g k z n ω) atTop (𝓝 (a k z ω)) :=
      ae_all_iff.2 fun k => (ae_ball_iff J.countable_toSet).2 fun z _ => hgt k z
    filter_upwards [hall] with ω hω
    refine (Tendsto.liminf_eq ?_).symm
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.const_mul _ ?_)
    unfold dens
    refine (Real.continuous_exp.tendsto _).comp (tendsto_finsetSum _ fun k _ => ?_)
    refine Tendsto.sub ?_ (Tendsto.div_const ?_ 2)
    · exact tendsto_finsetSum _ fun z hz => (hω k z hz).mul_const _
    · exact tendsto_finsetSum _ fun z hz => ((hω k z hz).pow 2).mul_const _
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le fun n => (hdm _ (hgm n)).ennreal_ofReal).trans ?_
  have hle : ∀ n, ∫⁻ ω, ENNReal.ofReal
      (f ω * dens J (fun k z => g k z n) (dW S lam p) (dA lam p) p.size ω) ∂S.P ≤
        ENNReal.ofReal α := fun n => by
    have hi : Integrable (fun ω => f ω * dens J (fun k z => g k z n) (dW S lam p) (dA lam p)
        p.size ω) S.P := ((hZ n).2.integrable one_le_two).bdd_mul (c := 1) hfm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hf.2.1 ω).1]; exact (hf.2.1 ω).2)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun ω => mul_nonneg (hf.2.1 ω).1 (dens_pos _ ω).le)]
    exact ENNReal.ofReal_le_ofReal (hZ n).1
  refine (liminf_le_liminf (Eventually.of_forall hle)).trans ?_
  simp

/-- Let `D` be square integrable. If under the weight `D` every simple price field has mean gain
after costs at most zero, then so does every bet from the past, of absolute value at most one, on
one price channel over one interval of the grid. -/
theorem drift_ext {ζ : ℝ} {D : S.Ω → ℝ} (hD : MemLp D 2 S.P)
    (hK : ∀ g : SimpleField S lam, ∫ ω, D ω * (g.integral .price ω - g.cost ζ ω) ∂S.P ≤ 0)
    {k : ℕ} (hk : k < p.size) (j : Channel lam) {g : S.Ω → ℝ}
    (hg : Measurable[S.pastPaths lam (tm p k)] g) (hgb : ∀ ω, |g ω| ≤ 1) :
    ∫ ω, D ω * (g ω * dW S lam p k (.price, j) ω -
      driftBound ζ lam j * |g ω| * dA lam p k (.price, j)) ∂S.P ≤ 0 := by
  classical
  obtain ⟨h, h1, h2, h3⟩ := approx_seq hg hgb
  have hle : ∀ n, ∫ ω, D ω * (h n ω * dW S lam p k (.price, j) ω -
      driftBound ζ lam j * |h n ω| * dA lam p k (.price, j)) ∂S.P ≤ 0 := by
    intro n
    let G : SimpleField S lam :=
      { size := p.size
        time := p.time
        time_zero := p.time_zero
        time_last := p.time_last
        time_strictMono := p.time_strictMono
        supp := {j}
        coeff := fun i _ ω => if i = ⟨k, hk⟩ then h n ω else 0
        coeff_past := fun i _ => by
          by_cases hi : i = ⟨k, hk⟩
          · simp only [hi, ite_true]
            rw [← tm_castSucc]
            exact h1 n
          · simp only [hi, ite_false]
            exact isPastCylinder_const S lam _ 0 }
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))) (hK G)
    have e1 : G.integral .price ω = h n ω * dW S lam p k (.price, j) ω := by
      simp only [SimpleField.integral, G, Finset.sum_singleton]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin p.size) (fun i _ hi => by simp [hi])
        (fun hi => absurd (Finset.mem_univ _) hi)]
      simp only [ite_true, dW, pathIncr]
      rw [← tm_castSucc, ← tm_succ]
    have e2 : G.cost ζ ω = driftBound ζ lam j * |h n ω| * dA lam p k (.price, j) := by
      simp only [SimpleField.cost, G, Finset.sum_singleton]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin p.size) (fun i _ hi => by simp [hi])
        (fun hi => absurd (Finset.mem_univ _) hi)]
      simp only [ite_true, coe_dA]
      rw [← tm_castSucc, ← tm_succ]
    simp only [e1, e2]
  have hWL : MemLp (dW S lam p k (.price, j)) 2 S.P := (memLp_path _ _ _).sub (memLp_path _ _ _)
  have hb : Integrable (fun ω => |D ω * dW S lam p k (.price, j) ω| +
      |driftBound ζ lam j * dA lam p k (.price, j)| * |D ω|) S.P :=
    (int_mul hD hWL).abs.fun_add ((hD.integrable one_le_two).abs.const_mul _)
  have hhm : ∀ n, Measurable (h n) := fun n =>
    (measurable_cylinder (h1 n)).mono (pastPaths_le S lam _) le_rfl
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence _ (fun n => ?_) hb (fun n => ?_)
    ?_) hle
  · exact hD.aestronglyMeasurable.mul (((hhm n).aestronglyMeasurable.mul
      hWL.aestronglyMeasurable).sub (((hhm n).aestronglyMeasurable.norm.const_mul _).mul_const _))
  · refine ae_of_all _ fun ω => ?_
    have h4 := h2 n ω
    have h5 : |h n ω| * |D ω * dW S lam p k (.price, j) ω| ≤ |D ω * dW S lam p k (.price, j) ω| :=
      mul_le_of_le_one_left (abs_nonneg _) h4
    have h6 : |h n ω| * (|driftBound ζ lam j * dA lam p k (.price, j)| * |D ω|) ≤
        |driftBound ζ lam j * dA lam p k (.price, j)| * |D ω| :=
      mul_le_of_le_one_left (by positivity) h4
    rw [Real.norm_eq_abs, show D ω * (h n ω * dW S lam p k (.price, j) ω -
      driftBound ζ lam j * |h n ω| * dA lam p k (.price, j)) =
        h n ω * (D ω * dW S lam p k (.price, j) ω) -
        |h n ω| * ((driftBound ζ lam j * dA lam p k (.price, j)) * D ω) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (h n ω), abs_mul |h n ω|, abs_abs, abs_mul (driftBound ζ lam j * _) (D ω)]
    exact add_le_add h5 h6
  · filter_upwards [h3] with ω hω
    exact ((hω.mul_const _).sub (((hω.abs).const_mul _).mul_const _)).const_mul _

/-- The past at time zero is trivial: a function with mean one has conditional mean one. -/
theorem cond_zero {D : S.Ω → ℝ} (hD : MemLp D 2 S.P) (h1 : ∫ ω, D ω ∂S.P = 1) :
    S.P[D | S.pastPaths lam 0] =ᵐ[S.P] fun _ => 1 := by
  have hm := pastPaths_le S lam 0
  set E := S.P[D | S.pastPaths lam 0] with hE
  have hEm : Measurable[S.pastPaths lam 0] E := stronglyMeasurable_condExp.measurable
  have hEi : MemLp E 2 S.P := hD.condExp one_le_two
  have hg : MemLp (fun ω => E ω - 1) 2 S.P := hEi.sub (memLp_const 1)
  have hE1 : ∫ ω, E ω ∂S.P = 1 := by rw [hE, integral_condExp hm, h1]
  have h0 := orth_past (lam := lam) (x := 0) hg (fun T θ φ => by
    have hz : ∀ᵐ ω ∂S.P, ∀ i ∈ T, S.path lam i.1.1 i.1.2 i.2 ω = 0 := by
      refine (ae_ball_iff T.countable_toSet).2 fun i _ => ?_
      have : (i.2 : ℝ) = 0 := le_antisymm i.2.2.2 i.2.2.1
      rw [this]
      exact path_zero_ae S lam i.1.1 i.1.2
    have e : ∫ ω, (E ω - 1) * Real.cos (∑ i ∈ T, θ i * S.path lam i.1.1 i.1.2 i.2 ω + φ) ∂S.P =
        ∫ ω, (E ω - 1) * Real.cos φ ∂S.P := by
      refine integral_congr_ae ?_
      filter_upwards [hz] with ω hω
      rw [Finset.sum_eq_zero fun i hi => by rw [hω i hi, mul_zero], zero_add]
    rw [e, integral_mul_const, integral_sub (hEi.integrable one_le_two) (integrable_const _), hE1]
    simp) (hEm.sub_const 1) hg
  have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (E ω - 1))
    (int_mul hg hg)).1 h0
  filter_upwards [h2] with ω hω
  have := mul_self_eq_zero.1 hω
  linarith

end Hedge

end ConditionalDriftTestPower
