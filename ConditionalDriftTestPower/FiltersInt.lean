/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersApprox
public import ConditionalDriftTestPower.FiltersField

/-!
# Existence and uniqueness of filter integrals
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞}

/-- The Gaussian integral is an isometry. -/
theorem eLpNorm_wint {g : Score × Channel lam × ℝ → ℝ} (hg : MemLp g 2 (chanMeasure lam)) :
    eLpNorm (wint S lam g) 2 S.P = eLpNorm g 2 (chanMeasure lam) := by
  rw [eLpNorm_eq_sqrt hg, eLpNorm_eq_sqrt (Lp.memLp (wint S lam g))]
  have := integral_wint_mul_wint (S := S) hg hg
  simp only [← sq] at this
  rw [this]

theorem wint_sub_ae {g h : Score × Channel lam × ℝ → ℝ} (hg : MemLp g 2 (chanMeasure lam))
    (hh : MemLp h 2 (chanMeasure lam)) :
    wint S lam (fun z => g z - h z) =ᵐ[S.P] fun ω => wint S lam g ω - wint S lam h ω := by
  have e : (fun z => g z - h z) = fun z => g z + (-1) * h z := by ext z; ring
  rw [e, wint_add hg (hh.const_mul (-1)), wint_smul hh]
  filter_upwards [Lp.coeFn_add (wint S lam g) ((-1 : ℝ) • wint S lam h),
    Lp.coeFn_smul (-1 : ℝ) (wint S lam h)] with ω h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  ring

theorem eLpNorm_wint_sub {g h : Score × Channel lam × ℝ → ℝ} (hg : MemLp g 2 (chanMeasure lam))
    (hh : MemLp h 2 (chanMeasure lam)) :
    eLpNorm (fun ω => wint S lam g ω - wint S lam h ω) 2 S.P =
      eLpNorm (fun z => g z - h z) 2 (chanMeasure lam) := by
  rw [← eLpNorm_congr_ae (wint_sub_ae (S := S) hg hh)]
  exact eLpNorm_wint (hg.sub hh)

theorem eLpNorm_pairField_zero {g : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam)) :
    eLpNorm (pairField g fun _ => 0) 2 (chanMeasure lam) = eLpNorm g 2 (clockMeasure lam) := by
  have h0 : MemLp (fun _ : Channel lam × ℝ => (0 : ℝ)) 2 (clockMeasure lam) := MemLp.zero'
  rw [eLpNorm_eq_sqrt hg, eLpNorm_eq_sqrt (memLp_pairField hg h0), integral_pair_sq hg h0]
  simp

theorem pairField_sub (g h g' h' : Channel lam × ℝ → ℝ) :
    (fun z => pairField g h z - pairField g' h' z) =
      pairField (fun z => g z - g' z) fun z => h z - h' z := by
  ext ⟨a, z⟩; cases a <;> rfl

/-- Price integrals of deterministic functions are at the same distance as the functions. -/
theorem eLpNorm_price_sub {g h : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam))
    (hh : MemLp h 2 (clockMeasure lam)) :
    eLpNorm (fun ω => wint S lam (pairField g fun _ => 0) ω - wint S lam (pairField h fun _ => 0) ω)
      2 S.P = eLpNorm (fun z => g z - h z) 2 (clockMeasure lam) := by
  rw [eLpNorm_wint_sub (memLp_pairField hg MemLp.zero') (memLp_pairField hh MemLp.zero'),
    pairField_sub]
  simp only [sub_zero]
  exact eLpNorm_pairField_zero (hg.sub hh)

/-- Every filter integral equals the Gaussian integral of the filter almost surely. -/
theorem ae_eq_of_isFilterIntegral {g : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam))
    {I : S.Ω → ℝ} (hI : S.IsFilterIntegral lam g I) :
    I =ᵐ[S.P] wint S lam (pairField g fun _ => 0) := by
  obtain ⟨hIm, u, hdet, hval, hint⟩ := hI
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure S.P
  have hum : ∀ k, MemLp ((u k).value ω₀) 2 (clockMeasure lam) := by
    intro k
    unfold SimpleField.value
    refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
    exact memLp_indicator_const 2
      ((measurableSet_singleton _).prod measurableSet_Ioc).nullMeasurableSet _
      (Or.inr (measure_ne_top _ _))
  have hw : ∀ k, wint S lam (pairField ((u k).value ω₀) fun _ => 0) =ᵐ[S.P]
      (u k).integral .price := fun k => by
    rw [← single_price]; exact (wint_simple (u k) (hdet k) .price ω₀).2
  have h2 : Tendsto (fun k => eLpNorm (fun ω => (u k).integral .price ω -
      wint S lam (pairField g fun _ => 0) ω) 2 S.P) atTop (𝓝 0) := by
    refine (hval ω₀).congr fun k => ?_
    rw [← eLpNorm_price_sub (S := S) (hum k) hg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hw k] with ω h
    rw [h]
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm (f := fun k => (u k).integral .price) (g := I)
      two_ne_zero hint)
    (tendstoInMeasure_of_tendsto_eLpNorm (f := fun k => (u k).integral .price)
      (g := wint S lam (pairField g fun _ => 0)) two_ne_zero h2)

/-- Every square-integrable deterministic function has a filter integral. -/
theorem exists_isFilterIntegral (S : GaussianPaths.{u}) {g : Channel lam × ℝ → ℝ}
    (hg : MemLp g 2 (clockMeasure lam)) : ∃ I : S.Ω → ℝ, S.IsFilterIntegral lam g I := by
  have h1 := fun k : ℕ => exists_step_near hg (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  choose f hf hfg using h1
  choose J F hF hs using hf
  choose p hp using fun k => exists_grid (F k) (hF k)
  have hm := aestronglyMeasurable_wint (S := S) (lam := lam) (pairField g fun _ => 0)
  refine ⟨hm.mk _, hm.stronglyMeasurable_mk.measurable,
    fun k => detField S (p k) (J k) (f k), fun _ _ _ _ _ => rfl, fun ω => ?_, ?_⟩
  · simp only [detField_value (hs _) (hp _)]
    exact tendsto_of_le_ofReal hfg
  · refine tendsto_of_le_ofReal fun k => ?_
    refine le_trans (le_of_eq ?_) (hfg k)
    rw [← eLpNorm_price_sub (S := S) ((hs k).memLp (hF k)) hg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [wint_single_step (S := S) (hs k) (hp k) .price, hm.ae_eq_mk] with ω h1 h2
    rw [← h1, ← h2, single_price]

end ConditionalDriftTestPower.Filters
