/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersPower

/-!
# The optimal test of one deterministic density against another
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞}

/-- For fields `A = n + r` with `‖r‖ = s > 0`, a test of size at most `α` under the density of `n`
has power at most `Φ(Φ⁻¹(α) + s)` under the density of `A`. With equality it agrees almost
surely with the test that rejects when the integral of `r` is above a threshold. -/
theorem neyman_pearson {A n r : Score × Channel lam × ℝ → ℝ} (hA : ∀ z, A z = n z + r z)
    (hn : MemLp n 2 (chanMeasure lam)) (hr : MemLp r 2 (chanMeasure lam)) {s : ℝ} (hs : 0 < s)
    (hrs : ∫ z, r z ^ 2 ∂chanMeasure lam = s ^ 2) {α : ℝ} (hα : 0 < α ∧ α < 1) {f : S.Ω → ℝ}
    (hf : AEStronglyMeasurable f S.P) (h01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hsize : ∫ ω, f ω * expDensity S lam n ω ∂S.P ≤ α) :
    ∫ ω, f ω * expDensity S lam A ω ∂S.P ≤ normalCDF (normalQuantile α + s) ∧
      (∫ ω, f ω * expDensity S lam A ω ∂S.P = normalCDF (normalQuantile α + s) →
        f =ᵐ[S.P] {ω | s * normalQuantile (1 - α) + ∫ z, r z * n z ∂chanMeasure lam <
          wint S lam r ω}.indicator fun _ => 1) := by
  obtain rfl : A = fun z => n z + r z := funext hA
  have hAm : MemLp (fun z => n z + r z) 2 (chanMeasure lam) := hn.add hr
  set m := ∫ z, r z * n z ∂chanMeasure lam with hm
  set t := s * normalQuantile (1 - α) + m with ht
  set ψ : S.Ω → ℝ := {ω | t < wint S lam r ω}.indicator fun _ => 1 with hψ
  set L := expDensity S lam fun z => n z + r z with hL
  set Z := expDensity S lam n with hZ
  set k := Real.exp (t - m - s ^ 2 / 2) with hk
  have hrn : Integrable (fun z => r z * n z) (chanMeasure lam) := hr.integrable_mul hn
  have hrA : ∫ z, r z * (n z + r z) ∂chanMeasure lam = m + s ^ 2 := by
    rw [← hrs, hm, ← integral_add hrn hr.integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have hA2 : ∫ z, (n z + r z) ^ 2 ∂chanMeasure lam =
      ∫ z, n z ^ 2 ∂chanMeasure lam + 2 * m + s ^ 2 := by
    rw [← hrs, hm, ← integral_const_mul, ← integral_add hn.integrable_sq (hrn.const_mul 2),
      ← integral_add (f := fun z => n z ^ 2 + 2 * (r z * n z))
        (hn.integrable_sq.add (hrn.const_mul 2)) hr.integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have hψL : ∫ ω, ψ ω * L ω ∂S.P = normalCDF (normalQuantile α + s) := by
    rw [hψ, hL, integral_tail_expDensity hr hAm hs hrs, hrA, ht, normalQuantile_one_sub hα]
    congr 1
    field_simp
    ring
  have hψZ : ∫ ω, ψ ω * Z ω ∂S.P = α := by
    rw [hψ, hZ, integral_tail_expDensity hr hn hs hrs, ← hm, ht, normalQuantile_one_sub hα]
    have : (m - (s * -normalQuantile α + m)) / s = normalQuantile α := by field_simp; ring
    rw [this, normalCDF_normalQuantile hα.1 hα.2]
  have hLi : Integrable L S.P := integrable_expDensity hAm
  have hZi : Integrable Z S.P := integrable_expDensity hn
  have hψm : AEStronglyMeasurable ψ S.P :=
    (aemeasurable_const.indicator₀ ((Lp.aestronglyMeasurable
      (wint S lam r)).aemeasurable.nullMeasurableSet_preimage
        measurableSet_Ioi)).aestronglyMeasurable
  have hψ01 : ∀ ω, 0 ≤ ψ ω ∧ ψ ω ≤ 1 := by
    intro ω
    by_cases h : ω ∈ {ω | t < wint S lam r ω}
    · rw [hψ, Set.indicator_of_mem h]; simp
    · rw [hψ, Set.indicator_of_notMem h]; simp
  have hmul : ∀ {φ G : S.Ω → ℝ}, AEStronglyMeasurable φ S.P → (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) →
      Integrable G S.P → Integrable (fun ω => φ ω * G ω) S.P := fun hφ h h' =>
    h'.bdd_mul (c := 1) hφ (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h ω).1]; exact (h ω).2)
  have hratio : ∀ᵐ ω ∂S.P, L ω - k * Z ω =
      Z ω * (Real.exp (wint S lam r ω - m - s ^ 2 / 2) - k) := by
    have hadd := wint_add (S := S) hn hr
    filter_upwards [Lp.coeFn_add (wint S lam n) (wint S lam r)] with ω h
    have e : L ω = Z ω * Real.exp (wint S lam r ω - m - s ^ 2 / 2) := by
      rw [hL, hZ, expDensity, expDensity, hadd, h, hA2, Pi.add_apply, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    ring
  have hD : ∀ᵐ ω ∂S.P, 0 ≤ (ψ ω - f ω) * (L ω - k * Z ω) := by
    filter_upwards [hratio] with ω h
    rw [h]
    have hZ0 : 0 < Z ω := Real.exp_pos _
    by_cases h' : ω ∈ {ω | t < wint S lam r ω}
    · have h1 : ψ ω = 1 := Set.indicator_of_mem h' _
      have h2 : k ≤ Real.exp (wint S lam r ω - m - s ^ 2 / 2) :=
        Real.exp_le_exp.2 (by have : t < wint S lam r ω := h'; linarith)
      rw [h1]
      exact mul_nonneg (by linarith [(h01 ω).2]) (mul_nonneg hZ0.le (by linarith))
    · have h1 : ψ ω = 0 := Set.indicator_of_notMem h' _
      have h2 : Real.exp (wint S lam r ω - m - s ^ 2 / 2) ≤ k :=
        Real.exp_le_exp.2 (by have : wint S lam r ω ≤ t := not_lt.1 h'; linarith)
      rw [h1]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(h01 ω).1])
        (mul_nonpos_of_nonneg_of_nonpos hZ0.le (by linarith))
  have hDi : Integrable (fun ω => (ψ ω - f ω) * (L ω - k * Z ω)) S.P := by
    have := ((hmul hψm hψ01 hLi).sub (hmul hf h01 hLi)).sub
      (((hmul hψm hψ01 hZi).sub (hmul hf h01 hZi)).const_mul k)
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    ring
  have hDe : ∫ ω, (ψ ω - f ω) * (L ω - k * Z ω) ∂S.P =
      normalCDF (normalQuantile α + s) - ∫ ω, f ω * L ω ∂S.P -
        k * (α - ∫ ω, f ω * Z ω ∂S.P) := by
    rw [← hψL, ← hψZ, ← integral_sub (hmul hψm hψ01 hLi) (hmul hf h01 hLi),
      ← integral_sub (hmul hψm hψ01 hZi) (hmul hf h01 hZi), ← integral_const_mul,
      ← integral_sub (f := fun ω => ψ ω * L ω - f ω * L ω)
        (g := fun ω => k * (ψ ω * Z ω - f ω * Z ω))
        ((hmul hψm hψ01 hLi).sub (hmul hf h01 hLi))
        (((hmul hψm hψ01 hZi).sub (hmul hf h01 hZi)).const_mul k)]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have hk0 : 0 < k := Real.exp_pos _
  have hcs : 0 ≤ k * (α - ∫ ω, f ω * Z ω ∂S.P) := mul_nonneg hk0.le (by linarith)
  have hD0 := integral_nonneg_of_ae hD
  refine ⟨by linarith, fun heq => ?_⟩
  have hz : ∫ ω, (ψ ω - f ω) * (L ω - k * Z ω) ∂S.P = 0 := le_antisymm (by linarith) hD0
  have hz' := (integral_eq_zero_iff_of_nonneg_ae hD hDi).1 hz
  have hat : ∀ᵐ ω ∂S.P, wint S lam r ω ≠ t := by
    have hl := hasLaw_wint (S := S) hr
    rw [hrs] at hl
    have hv : (s ^ 2).toNNReal ≠ 0 := by
      rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    have h0 : (S.P.map (wint S lam r)) {t} = 0 := by rw [hl.map_eq]; exact measure_singleton t
    rw [Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_singleton t)] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [hz', hratio, hat] with ω h1 h2 h3
  rw [h2, Pi.zero_apply] at h1
  have hZ0 : Z ω ≠ 0 := (Real.exp_pos _).ne'
  have h4 : Real.exp (wint S lam r ω - m - s ^ 2 / 2) - k ≠ 0 := by
    rw [sub_ne_zero, hk, Ne, Real.exp_eq_exp]
    intro h
    exact h3 (by linarith)
  have h5 := (mul_eq_zero.1 h1).resolve_right (mul_ne_zero hZ0 h4)
  linarith

end ConditionalDriftTestPower.Filters
