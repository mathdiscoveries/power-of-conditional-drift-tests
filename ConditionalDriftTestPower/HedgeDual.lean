/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.HedgeCone

/-!
# A strictly positive separating density and the constants of the comparison
-/

@[expose] public section

namespace ConditionalDriftTestPower

namespace Hedge

open MeasureTheory ProbabilityTheory Filter Topology StepDensity
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {p : Grid}

theorem integral_condExp_mul' {m : MeasurableSpace S.Ω} (hm : m ≤ S.mΩ) {D X : S.Ω → ℝ}
    (hD : MemLp D 2 S.P) (hX : Measurable[m] X) (hXi : MemLp X 2 S.P) :
    ∫ ω, (S.P[D | m]) ω * X ω ∂S.P = ∫ ω, D ω * X ω ∂S.P := by
  have h := condExp_mul_of_stronglyMeasurable_right (μ := S.P) (m := m) (f := D) (g := X)
    hX.stronglyMeasurable (int_mul hD hXi) (hD.integrable one_le_two)
  rw [← integral_condExp hm (f := fun ω => D ω * X ω)]
  exact integral_congr_ae h.symm

/-- If no gain nearly exceeds `h`, there is a square-integrable function of the paths, bounded below
by a positive constant and with mean one, that separates `h` from all gains. -/
theorem hedge_or_density {ζ : ℝ} (hζ : 0 ≤ ζ) {h : S.Ω → ℝ} (hhm : Measurable[S.pathSigma lam] h)
    (hh : MemLp h 2 S.P) {ε : ℝ} (hε : 0 < ε) :
    (∃ g : SimpleField S lam, ∫ ω, max (h ω - gain ζ g ω) 0 ^ 2 ∂S.P ≤ ε) ∨
      ∃ (D : S.Ω → ℝ) (δ : ℝ), 0 < δ ∧ Measurable[S.pathSigma lam] D ∧ MemLp D 2 S.P ∧
        (∀ᵐ ω ∂S.P, δ ≤ D ω) ∧ ∫ ω, D ω ∂S.P = 1 ∧ 0 < ∫ ω, D ω * h ω ∂S.P ∧
        ∀ g : SimpleField S lam, ∫ ω, D ω * gain ζ g ω ∂S.P ≤ 0 := by
  rcases hedge_or_separate (lam := lam) hζ hh hε with h0 | ⟨D₀, hD₀, hρ, hs, hK⟩
  · exact Or.inl h0
  right
  have hm := pathSigma_le S lam
  set E := S.P[D₀ | S.pathSigma lam] with hE
  have hEm : Measurable[S.pathSigma lam] E := stronglyMeasurable_condExp.measurable
  have hEi : MemLp E 2 S.P := hD₀.condExp one_le_two
  have hE0 : 0 ≤ᵐ[S.P] E := condExp_nonneg hρ
  have hEh : 0 < ∫ ω, E ω * h ω ∂S.P := by rwa [hE, integral_condExp_mul' hm hD₀ hhm hh]
  have hEK : ∀ g : SimpleField S lam, ∫ ω, E ω * gain ζ g ω ∂S.P ≤ 0 := fun g => by
    rw [hE, integral_condExp_mul' hm hD₀ (measurable_gain ζ g) (memLp_gain ζ g)]
    exact hK g
  set e := ∫ ω, E ω ∂S.P with he
  have he0 : 0 < e := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hE0) fun h1 => hEh.ne' ?_
    have h2 := (integral_eq_zero_iff_of_nonneg_ae hE0 (hEi.integrable one_le_two)).1 h1.symm
    rw [integral_eq_zero_of_ae]
    filter_upwards [h2] with ω hω
    simp [hω]
  set s := (∫ ω, E ω * h ω ∂S.P) / e with hsdef
  have hs0 : 0 < s := div_pos hEh he0
  set T := ∫ ω, h ω ∂S.P with hT
  set δ := min (1 / 2) (s / (4 * (|T| + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδT : δ * |T| ≤ s / 4 := by
    have h1 : δ * (|T| + 1) ≤ s / 4 := by
      calc δ * (|T| + 1) ≤ s / (4 * (|T| + 1)) * (|T| + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = s / 4 := by field_simp
    nlinarith
  have hint : ∀ {X : S.Ω → ℝ}, MemLp X 2 S.P → ∫ ω, ((1 - δ) / e * E ω + δ) * X ω ∂S.P =
      (1 - δ) / e * ∫ ω, E ω * X ω ∂S.P + δ * ∫ ω, X ω ∂S.P := by
    intro X hX
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((int_mul hEi hX).const_mul _)
      ((hX.integrable one_le_two).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  refine ⟨fun ω => (1 - δ) / e * E ω + δ, δ, hδ0, (hEm.const_mul _).add_const _,
    (hEi.const_mul _).add (memLp_const _), ?_, ?_, ?_, fun g => ?_⟩
  · filter_upwards [hE0] with ω hω
    have : 0 ≤ (1 - δ) / e * E ω := mul_nonneg (div_nonneg (by linarith) he0.le) hω
    linarith
  · have h1 := hint (X := fun _ => 1) (memLp_const 1)
    simp only [mul_one] at h1
    rw [h1, ← he]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    field_simp
    ring
  · rw [hint hh, ← hT]
    have h1 : (1 - δ) / e * ∫ ω, E ω * h ω ∂S.P = (1 - δ) * s := by rw [hsdef]; ring
    have h2 : -(δ * |T|) ≤ δ * T := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le T) hδ0.le
    rw [h1]
    nlinarith
  · rw [hint (memLp_gain ζ g)]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith : 0 ≤ 1 - δ) he0.le) (hEK g)
    have h2 := mul_nonpos_of_nonneg_of_nonpos hδ0.le (integral_gain_nonpos hζ g)
    linarith

/-- The constants of the comparison. -/
theorem exists_constants {δ γ M : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hM : 0 ≤ M) :
    ∃ R η ε : ℝ, 0 < R ∧ 0 < η ∧ η ≤ 1 ∧ 0 < ε ∧
      √(Real.exp (2 * R) * (4 * η + 2 * ε)) ≤ γ / 4 ∧
      √(M * (M / (δ ^ 2 * R) + ε / (η * δ ^ 2 / 4))) ≤ γ / 4 := by
  set R := 32 * M ^ 2 / (δ ^ 2 * γ ^ 2) + 1 with hR
  have hR0 : 0 < R := by positivity
  set X := Real.exp (2 * R) with hX
  have hX0 : 0 < X := Real.exp_pos _
  set η := min 1 (γ ^ 2 / (128 * X)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  set ε := min (γ ^ 2 / (64 * X)) (γ ^ 2 * (η * δ ^ 2) / (128 * (M + 1))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨R, η, ε, hR0, hη0, min_le_left _ _, hε0, ?_, ?_⟩
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : X * η ≤ γ ^ 2 / 128 := by
      calc X * η ≤ X * (γ ^ 2 / (128 * X)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hX0.le
        _ = γ ^ 2 / 128 := by field_simp
    have h2 : X * ε ≤ γ ^ 2 / 64 := by
      calc X * ε ≤ X * (γ ^ 2 / (64 * X)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hX0.le
        _ = γ ^ 2 / 64 := by field_simp
    nlinarith
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : M * (M / (δ ^ 2 * R)) ≤ γ ^ 2 / 32 := by
      have h3 : 32 * M ^ 2 ≤ γ ^ 2 * (δ ^ 2 * R) := by
        have : γ ^ 2 * (δ ^ 2 * R) = 32 * M ^ 2 + γ ^ 2 * δ ^ 2 := by
          rw [hR]; field_simp
        rw [this]
        have : 0 ≤ γ ^ 2 * δ ^ 2 := by positivity
        linarith
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    have h2 : M * (ε / (η * δ ^ 2 / 4)) ≤ γ ^ 2 / 32 := by
      have h3 : ε * (128 * (M + 1)) ≤ γ ^ 2 * (η * δ ^ 2) := by
        rw [← le_div_iff₀ (by positivity)]
        exact min_le_right _ _
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    rw [mul_add]
    nlinarith

/-- On a fine grid the conditional variances of the steps of a step field are small. -/
theorem exists_fine (v : StepField S lam p) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (q : Grid) (h : Refines q p), ∀ k < q.size, ∀ ω,
      quad v.supp (ext (refine v h) k) (dA lam q k) ω ≤ κ := by
  obtain ⟨C, hC0, hC⟩ := ext_bdd v
  choose L hL0 hL using fun j : ℕ => clock_sub_le lam j
  set K := C ^ 2 * ∑ z ∈ v.supp, L z.2 with hK
  have hK0 : 0 ≤ K := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun z _ => hL0 _)
  obtain ⟨q, h, -, hm⟩ := exists_common p p (η := κ / (K + 1)) (by positivity)
  refine ⟨q, h, fun k hk ω => ?_⟩
  have hb : ∀ z ω, |ext (refine v h) k z ω| ≤ C := fun z ω => by
    have := hC (index h ⟨k, hk⟩) z ω
    rw [ext_fin] at this
    simpa [ext, hk, refine] using this
  refine (quad_le hb ω).trans ?_
  have hv : ∀ z ∈ v.supp, (dA lam q k z : ℝ) ≤ L z.2 * (κ / (K + 1)) := fun z _ => by
    have e1 := tm_castSucc q ⟨k, hk⟩
    have e2 := tm_succ q ⟨k, hk⟩
    simp only at e1 e2
    rw [coe_dA]
    refine (hL z.2 _ _ (tm_mem q k).1 (tm_mono q k.le_succ) (tm_mem q _).2).trans ?_
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (hm _) (hL0 _)
  calc C ^ 2 * ∑ z ∈ v.supp, (dA lam q k z : ℝ)
      ≤ C ^ 2 * ∑ z ∈ v.supp, L z.2 * (κ / (K + 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv) (sq_nonneg _)
    _ = K / (K + 1) * κ := by rw [← Finset.sum_mul, hK]; ring
    _ ≤ 1 * κ := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith)) hκ.le
    _ = κ := one_mul κ

end Hedge

end ConditionalDriftTestPower
