/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.HedgeCut

/-!
# A positive function is close to an exponential density with bounded coefficients
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory ProbabilityTheory Filter Topology StepDensity
open scoped ENNReal NNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {J : Finset ι} {F : ℕ → MeasurableSpace Ω} {Δ : ℕ → ι → Ω → ℝ} {v : ℕ → ι → ℝ≥0} {D : Ω → ℝ}
  {K : Cut ι}

omit [IsProbabilityMeasure P] in
/-- Markov's inequality for the integral of a nonnegative function. -/
theorem markov {f : Ω → ℝ} (hf : Integrable f P) (h0 : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ f ω} ≤ (∫ ω, f ω ∂P) / t := by
  rw [le_div_iff₀ ht, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hf t

omit [IsProbabilityMeasure P] in
theorem integrable_quad {a : ι → Ω → ℝ} (ha : ∀ z, MemLp (a z) 2 P) (v : ι → ℝ≥0) :
    Integrable (quad J a v) P ∧ ∫ ω, quad J a v ω ∂P = ∑ z ∈ J, v z * ∫ ω, a z ω ^ 2 ∂P := by
  have h1 : ∀ z ∈ J, Integrable (fun ω => a z ω ^ 2 * (v z : ℝ)) P := fun z _ =>
    (ha z).integrable_sq.mul_const _
  refine ⟨by unfold quad; exact integrable_finsetSum _ h1, ?_⟩
  simp only [quad]
  rw [integral_finsetSum _ h1]
  exact Finset.sum_congr rfl fun z _ => by rw [integral_mul_const, mul_comm]

omit [IsProbabilityMeasure P] in
theorem quad_add_le (a b : ι → Ω → ℝ) (v : ι → ℝ≥0) (ω : Ω) :
    quad J a v ω ≤ 2 * quad J (fun z ω => a z ω - b z ω) v ω + 2 * quad J b v ω := by
  simp only [quad, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have h1 : (0 : ℝ) ≤ v z := (v z).2
  have h2 : a z ω ^ 2 ≤ 2 * (a z ω - b z ω) ^ 2 + 2 * b z ω ^ 2 := by
    nlinarith [sq_nonneg (a z ω - 2 * b z ω)]
  nlinarith [mul_le_mul_of_nonneg_right h2 h1]

theorem rr_sum_le (h : IsNoise F P J Δ v) (hD : MemLp D 2 P) {β : ℕ → ι → Ω → ℝ}
    (hβ : ∀ k z, Measurable[F k] (β k z)) (hβi : ∀ k z, MemLp (β k z) 2 P) (c : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ ω, rr F P J Δ v D k ω ^ 2 ∂P ≤
        ∫ ω, (D ω - (c + ∑ k ∈ Finset.range n, lin J (β k) (Δ k) ω)) ^ 2 ∂P ∧
      Integrable (fun ω => ∑ k ∈ Finset.range n,
        quad J (fun z ω => bb F P J Δ v D k z ω - β k z ω) (v k) ω) P ∧
      ∫ ω, ∑ k ∈ Finset.range n,
        quad J (fun z ω => bb F P J Δ v D k z ω - β k z ω) (v k) ω ∂P ≤
        ∫ ω, (D ω - (c + ∑ k ∈ Finset.range n, lin J (β k) (Δ k) ω)) ^ 2 ∂P := by
  have hb := bessel h hD hβ hβi c n
  have hq := fun k => integrable_quad (P := P) (J := J)
    (a := fun z ω => bb F P J Δ v D k z ω - β k z ω)
    (fun z => (memLp_coef (h.step k) hD z).sub (hβi k z)) (v k)
  rw [Finset.sum_add_distrib] at hb
  have h1 : 0 ≤ ∑ k ∈ Finset.range n, ∫ ω, rr F P J Δ v D k ω ^ 2 ∂P :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _
  have h2 : 0 ≤ ∑ k ∈ Finset.range n,
      ∑ z ∈ J, v k z * ∫ ω, (bb F P J Δ v D k z ω - β k z ω) ^ 2 ∂P :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (v k z).2 (integral_nonneg fun ω => sq_nonneg _)
  refine ⟨by linarith, integrable_finsetSum _ fun k _ => (hq k).1, ?_⟩
  rw [integral_finsetSum _ fun k _ => (hq k).1, Finset.sum_congr rfl fun k _ => (hq k).2]
  linarith

/-- The probability that one of the bounds fails. -/
theorem prob_compl (h : IsNoise F P J Δ v) (hD : MemLp D 2 P) (n : ℕ)
    (hδ : ∀ᵐ ω ∂P, K.δ ≤ D ω)
    (hdrift : ∀ k < n, ∀ z ∈ J, z ∈ K.A → ∀ g : Ω → ℝ, Measurable[F k] g → (∀ ω, |g ω| ≤ 1) →
      ∫ ω, D ω * (g ω * Δ k z ω - K.c z * |g ω| * v k z) ∂P ≤ 0)
    {β : ℕ → ι → Ω → ℝ} (hβ : ∀ k z, Measurable[F k] (β k z)) (hβi : ∀ k z, MemLp (β k z) 2 P)
    (hβq : ∀ k < n, ∀ ω, quad J (β k) (v k) ω ≤ K.η * K.δ ^ 2 / 4) (c : ℝ) :
    P.real (GG F P J Δ v D K n)ᶜ ≤ (∫ ω, D ω ^ 2 ∂P) / (K.δ ^ 2 * K.R) +
      (∫ ω, (D ω - (c + ∑ k ∈ Finset.range n, lin J (β k) (Δ k) ω)) ^ 2 ∂P) /
        (K.η * K.δ ^ 2 / 4) := by
  have hδ0 := K.δ_pos
  have hη0 := K.η_pos
  have hR0 := K.R_pos
  have hD0 : 0 ≤ᵐ[P] D := hδ.mono fun ω hω => hδ0.le.trans hω
  have hcδ : ∀ k, ∀ᵐ ω ∂P, K.δ ≤ (P[D | F k]) ω := fun k => by
    have h1 := condExp_mono (m := F k) (μ := P) (integrable_const K.δ) (hD.integrable one_le_two) hδ
    rwa [condExp_const (h.step k).le] at h1
  have hall : ∀ᵐ ω ∂P, ∀ k < n, K.δ ≤ (P[D | F k]) ω ∧
      ∀ z ∈ J, z ∈ K.A → |bb F P J Δ v D k z ω| ≤ K.c z * (P[D | F k]) ω := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k < n
    · have h2 : ∀ᵐ ω ∂P, ∀ z ∈ J, z ∈ K.A →
          |bb F P J Δ v D k z ω| ≤ K.c z * (P[D | F k]) ω := by
        refine (ae_ball_iff J.countable_toSet).2 fun z hz => ?_
        by_cases hA : z ∈ K.A
        · filter_upwards [abs_coef_le_of_drift (h.step k) hD hD0 hz (K.c_nonneg z)
            (hdrift k hk z hz hA)] with ω hω _
          exact hω
        · exact ae_of_all _ fun ω h => absurd h hA
      filter_upwards [hcδ k, h2] with ω h3 h4 _
      exact ⟨h3, h4⟩
    · exact ae_of_all _ fun ω h => absurd h hk
  set Q0 : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n,
    quad J (fun z ω => bb F P J Δ v D k z ω - (fun _ _ _ => 0 : ℕ → ι → Ω → ℝ) k z ω) (v k) ω
    with hQ0
  set Q1 : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n,
    quad J (fun z ω => bb F P J Δ v D k z ω - β k z ω) (v k) ω with hQ1
  obtain ⟨-, i0, e0⟩ := rr_sum_le h hD (β := fun _ _ _ => 0) (fun _ _ => measurable_const)
    (fun _ _ => memLp_const 0) 0 n
  obtain ⟨-, i1, e1⟩ := rr_sum_le h hD hβ hβi c n
  have e0' : ∫ ω, Q0 ω ∂P ≤ ∫ ω, D ω ^ 2 ∂P := by
    simpa [lin, hQ0] using e0
  have n0 : ∀ ω, 0 ≤ Q0 ω := fun ω => Finset.sum_nonneg fun k _ => quad_nonneg _ _ _ _
  have n1 : ∀ ω, 0 ≤ Q1 ω := fun ω => Finset.sum_nonneg fun k _ => quad_nonneg _ _ _ _
  have hsub : ∀ᵐ ω ∂P, ω ∈ (GG F P J Δ v D K n)ᶜ →
      ω ∈ {ω | K.δ ^ 2 * K.R ≤ Q0 ω} ∪ {ω | K.η * K.δ ^ 2 / 4 ≤ Q1 ω} := by
    filter_upwards [hall] with ω hω hG
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    obtain ⟨c0, c1⟩ := hcon
    have hqq : ∀ k < n, K.δ ^ 2 * qq F P J Δ v D k ω ≤ quad J (bb F P J Δ v D k) (v k) ω := by
      intro k hk
      have h3 := (hω k hk).1
      have h4 := hδ0.trans_le h3
      simp only [qq, quad, yy, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [div_pow, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h5 : K.δ ^ 2 ≤ (P[D | F k]) ω ^ 2 := pow_le_pow_left₀ hδ0.le h3 2
      have h6 : 0 ≤ bb F P J Δ v D k z ω ^ 2 * (v k z : ℝ) := by positivity
      nlinarith
    refine hG ⟨fun k hk => ⟨hω k hk, ?_⟩, ?_⟩
    · have h7 := quad_add_le (J := J) (bb F P J Δ v D k) (β k) (v k) ω
      have h8 : quad J (fun z ω => bb F P J Δ v D k z ω - β k z ω) (v k) ω ≤ Q1 ω :=
        Finset.single_le_sum (f := fun k => quad J (fun z ω => bb F P J Δ v D k z ω - β k z ω)
          (v k) ω) (fun k _ => quad_nonneg _ _ _ _) (Finset.mem_range.2 hk)
      have h9 := hβq k hk ω
      have h10 := hqq k hk
      have h11 : K.δ ^ 2 * qq F P J Δ v D k ω ≤ K.δ ^ 2 * K.η := by linarith
      exact le_of_mul_le_mul_left h11 (by positivity)
    · have h7 : K.δ ^ 2 * ∑ k ∈ Finset.range n, qq F P J Δ v D k ω ≤ Q0 ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        simpa using hqq k (Finset.mem_range.1 hk)
      exact le_of_mul_le_mul_left (h7.trans c0.le) (by positivity)
  calc P.real (GG F P J Δ v D K n)ᶜ
      ≤ P.real ({ω | K.δ ^ 2 * K.R ≤ Q0 ω} ∪ {ω | K.η * K.δ ^ 2 / 4 ≤ Q1 ω}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ P.real {ω | K.δ ^ 2 * K.R ≤ Q0 ω} + P.real {ω | K.η * K.δ ^ 2 / 4 ≤ Q1 ω} :=
        measureReal_union_le _ _
    _ ≤ _ := by
        refine add_le_add ((markov i0 n0 (by positivity)).trans ?_)
          ((markov i1 n1 (by positivity)).trans ?_)
        · exact div_le_div_of_nonneg_right e0' (by positivity)
        · exact div_le_div_of_nonneg_right e1 (by positivity)

/-- Let `D` be `F n`-measurable and square integrable, with `D ≥ δ` almost surely and mean one given
the start. Suppose a constant plus a sum of Gaussian steps with predictable square-integrable
coefficients and small conditional variances approximates `D` in mean square.
Assume that under the weight `D` each bet from the past, of absolute value at most one and
on a constrained coordinate, has mean gain after the costs `c` at most zero.
Then the integral of a measurable function with values in `[0, 1]` against `D` is at most its
integral against an exponential density whose coefficients satisfy the bounds `c` on the
constrained coordinates, plus the error displayed. -/
theorem compare (h : IsNoise F P J Δ v) (n : ℕ) (hDm : Measurable[F n] D) (hD : MemLp D 2 P)
    (hδ : ∀ᵐ ω ∂P, K.δ ≤ D ω) (h0 : P[D | F 0] =ᵐ[P] fun _ => 1)
    (hdrift : ∀ k < n, ∀ z ∈ J, z ∈ K.A → ∀ g : Ω → ℝ, Measurable[F k] g → (∀ ω, |g ω| ≤ 1) →
      ∫ ω, D ω * (g ω * Δ k z ω - K.c z * |g ω| * v k z) ∂P ≤ 0)
    {β : ℕ → ι → Ω → ℝ} (hβ : ∀ k z, Measurable[F k] (β k z)) (hβi : ∀ k z, MemLp (β k z) 2 P)
    (hβq : ∀ k < n, ∀ ω, quad J (β k) (v k) ω ≤ K.η * K.δ ^ 2 / 4) (c : ℝ) {ε : ℝ}
    (hε : ∫ ω, (D ω - (c + ∑ k ∈ Finset.range n, lin J (β k) (Δ k) ω)) ^ 2 ∂P ≤ ε)
    {f : Ω → ℝ} (hf : Measurable f) (hf01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) :
    ∫ ω, f ω * D ω ∂P ≤ ∫ ω, f ω * dens J (aa F P J Δ v D K) Δ v n ω ∂P +
      √(Real.exp (2 * K.R) * (4 * K.η + 2 * ε)) +
      √((∫ ω, D ω ^ 2 ∂P) * ((∫ ω, D ω ^ 2 ∂P) / (K.δ ^ 2 * K.R) + ε / (K.η * K.δ ^ 2 / 4))) := by
  classical
  have hδ0 := K.δ_pos
  have hη0 := K.η_pos
  set Z := dens J (aa F P J Δ v D K) Δ v n with hZ
  set G := GG F P J Δ v D K n with hG
  have hGm : MeasurableSet G := (h.step n).le _ (measurableSet_GG h n.le_succ)
  have hZi : MemLp Z 2 P := h.memLp_dens (measurable_aa h) quad_aa_bdd n
  have hcD : P[D | F n] = D := condExp_of_stronglyMeasurable (h.step n).le hDm.stronglyMeasurable
    (hD.integrable one_le_two)
  have hpot := potential_bound (K := K) h hD h0 n
  rw [hcD] at hpot
  have hrr := (rr_sum_le h hD hβ hβi c n).1.trans hε
  have hDZ : MemLp (fun ω => D ω - Z ω) 2 P := hD.sub hZi
  set u : Ω → ℝ := G.indicator fun ω => D ω - Z ω with hu
  have hui : MemLp u 2 P := hDZ.indicator hGm.nullMeasurableSet
  -- the part on the good event
  have p1 : ∫ ω, u ω ^ 2 ∂P ≤ Real.exp (2 * K.R) * (4 * K.η + 2 * ε) := by
    have hwi : Integrable (fun ω => ww F P J Δ v D K n ω *
        ((D ω - Z ω) ^ 2 + 4 * K.η * Z ω ^ 2)) P := by
      refine Integrable.bdd_mul (c := 1) (hDZ.integrable_sq.fun_add
        (hZi.integrable_sq.const_mul _)) ((measurable_ww h n.le_succ).mono (h.step n).le
          le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (ww_mem n ω).1]
      exact (ww_mem n ω).2
    have hpt : ∀ ω, u ω ^ 2 ≤ Real.exp (2 * K.R) *
        (ww F P J Δ v D K n ω * ((D ω - Z ω) ^ 2 + 4 * K.η * Z ω ^ 2)) := by
      intro ω
      by_cases hω : ω ∈ G
      · have h1 : 1 ≤ Real.exp (2 * K.R) * ww F P J Δ v D K n ω := by
          rw [show ww F P J Δ v D K n ω = Real.exp (-2 * ∑ k ∈ Finset.range n,
            quad J (aa F P J Δ v D K k) (v k) ω) by simp only [ww]; exact ite_eq_left hω,
            ← Real.exp_add]
          refine Real.one_le_exp ?_
          linarith [sum_quad_aa_le hω]
        have h2 : 0 ≤ (D ω - Z ω) ^ 2 + 4 * K.η * Z ω ^ 2 := by positivity
        rw [hu, Set.indicator_of_mem hω, ← mul_assoc]
        have h3 : 0 ≤ 4 * K.η * Z ω ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h1 h2]
      · rw [hu, Set.indicator_of_notMem hω]
        have := (ww_mem (F := F) (P := P) (J := J) (Δ := Δ) (v := v) (D := D) (K := K) n ω).1
        have h3 : 0 ≤ 4 * K.η * Z ω ^ 2 := by positivity
        have h4 := Real.exp_pos (2 * K.R)
        have h5 : 0 ≤ (D ω - Z ω) ^ 2 + 4 * K.η * Z ω ^ 2 := by positivity
        simpa using mul_nonneg h4.le (mul_nonneg this h5)
    refine (integral_mono hui.integrable_sq (hwi.const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (hpot.trans ?_) (Real.exp_pos _).le
    linarith
  -- the part on the bad event
  set g : Ω → ℝ := Gᶜ.indicator fun _ => 1 with hg
  have hgi : MemLp g 2 P := (memLp_const 1).indicator hGm.compl.nullMeasurableSet
  have hg2 : ∫ ω, g ω ^ 2 ∂P = P.real Gᶜ := by
    have : ∀ ω, g ω ^ 2 = Gᶜ.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
      by_cases hω : ω ∈ Gᶜ
      · simp only [hg, Set.indicator_of_mem hω, one_pow]
      · simp only [hg, Set.indicator_of_notMem hω]; norm_num
    simp only [this]
    rw [integral_indicator_const _ hGm.compl]
    simp
  have p2 : ∫ ω, D ω * g ω ∂P ≤ √((∫ ω, D ω ^ 2 ∂P) *
      ((∫ ω, D ω ^ 2 ∂P) / (K.δ ^ 2 * K.R) + ε / (K.η * K.δ ^ 2 / 4))) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ((integral_mul_sq_le hD hgi).trans ?_))
    rw [hg2]
    refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun ω => sq_nonneg _)
    refine (prob_compl h hD n hδ hdrift hβ hβi hβq c).trans ?_
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hε (by positivity))
  have p3 : ∫ ω, |u ω| ∂P ≤ √(Real.exp (2 * K.R) * (4 * K.η + 2 * ε)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have := integral_mul_sq_le (a := fun ω => |u ω|) hui.abs (memLp_const (1 : ℝ) (μ := P) (p := 2))
    simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, one_smul] at this
    exact this.trans p1
  have hfb : ∀ {w : Ω → ℝ}, Integrable w P → Integrable (fun ω => f ω * w ω) P := fun {w} hw =>
    hw.bdd_mul (c := 1) hf.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hf01 ω).1]; exact (hf01 ω).2)
  have i1 := hfb (hZi.integrable one_le_two)
  have i2 := (hui.integrable one_le_two).abs
  have i3 := int_mul hD hgi
  have hfin : ∫ ω, f ω * D ω ∂P ≤ ∫ ω, (f ω * Z ω + |u ω|) + D ω * g ω ∂P := by
    refine integral_mono_ae (hfb (hD.integrable one_le_two)) ((i1.fun_add i2).fun_add i3) ?_
    filter_upwards [hδ] with ω hω
    have hD0 : 0 ≤ D ω := hδ0.le.trans hω
    have hZ0 : 0 ≤ Z ω := (dens_pos n ω).le
    obtain ⟨f0, f1⟩ := hf01 ω
    by_cases hωG : ω ∈ G
    · have h1 : u ω = D ω - Z ω := by rw [hu, Set.indicator_of_mem hωG]
      have h2 : g ω = 0 := by rw [hg, Set.indicator_of_notMem (by simpa using hωG)]
      simp only [h1, h2, mul_zero, add_zero]
      have h3 : f ω * (D ω - Z ω) ≤ |D ω - Z ω| := by
        calc f ω * (D ω - Z ω) ≤ f ω * |D ω - Z ω| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) f0
          _ ≤ |D ω - Z ω| := mul_le_of_le_one_left (abs_nonneg _) f1
      linarith
    · have h2 : g ω = 1 := by rw [hg, Set.indicator_of_mem (by simpa using hωG)]
      have h3 := mul_le_of_le_one_left hD0 f1
      have h4 := mul_nonneg f0 hZ0
      have h5 := abs_nonneg (u ω)
      simp only [h2, mul_one]
      linarith
  rw [integral_add (i1.fun_add i2) i3, integral_add i1 i2] at hfin
  linarith

end Hedge

end ConditionalDriftTestPower
