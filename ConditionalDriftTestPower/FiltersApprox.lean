/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersDense
public import ConditionalDriftTestPower.GaussianIsometry

/-!
# Step functions with prescribed norm near two unit filters
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {lam : ℝ≥0∞}

/-- The mean-square seminorm is the root of the integral of the square. -/
theorem eLpNorm_eq_sqrt {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : eLpNorm f 2 μ = ENNReal.ofReal √(∫ x, f x ^ 2 ∂μ) := by
  rw [← norm_sq_toLp hf, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp,
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

theorem integral_sq_eq {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ∫ x, f x ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [← norm_sq_toLp hf, Lp.norm_toLp]

/-- Near a function that vanishes off `B` there is a step function that vanishes off `B` and has
the same norm. Here `B` is the set of times up to `x₀`, or of times after `x₀`. -/
theorem exists_step_exact {g : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam)) {x₀ : ℝ}
    (hx : x₀ ∈ Set.Icc (0 : ℝ) 1) (B : Set (Channel lam × ℝ))
    (hB : (∀ z, z ∈ B ↔ z.2 ≤ x₀) ∨ ∀ z, z ∈ B ↔ x₀ < z.2) (hgB : ∀ z, z ∉ B → g z = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ f, IsStepFun f ∧ (∀ z, z ∉ B → f z = 0) ∧
      eLpNorm (fun z => f z - g z) 2 (clockMeasure lam) ≤ ENNReal.ofReal ε ∧
      ∫ z, f z ^ 2 ∂clockMeasure lam = ∫ z, g z ^ 2 ∂clockMeasure lam := by
  by_cases h0 : ‖hg.toLp g‖ = 0
  · refine ⟨fun _ => 0, IsStepFun.zero, fun _ _ => rfl, ?_, ?_⟩
    · have : eLpNorm (fun z => 0 - g z) 2 (clockMeasure lam) = eLpNorm g 2 (clockMeasure lam) := by
        simp only [zero_sub]; exact eLpNorm_neg g 2 _
      rw [this, eLpNorm_eq_sqrt hg, ← norm_sq_toLp hg, h0]
      simp
    · rw [← norm_sq_toLp hg, h0]; simp
  have hρ : 0 < ‖hg.toLp g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  set δ := min (ε / 2) (‖hg.toLp g‖ / 2) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) (half_pos hρ)
  obtain ⟨f₀, hf₀, hn⟩ := exists_step_near hg hδ0
  have hh : IsStepFun (B.indicator f₀) := hf₀.restrict hx B hB
  have hn' : eLpNorm (fun z => B.indicator f₀ z - g z) 2 (clockMeasure lam) ≤ ENNReal.ofReal δ := by
    refine (eLpNorm_mono (hh.memLp.sub hg).aestronglyMeasurable fun z => ?_).trans hn
    by_cases hz : z ∈ B
    · rw [Pi.sub_apply, Set.indicator_of_mem hz]
    · rw [Pi.sub_apply, Set.indicator_of_notMem hz, hgB z hz]; simp
  have hd : ‖hh.memLp.toLp _ - hg.toLp g‖ ≤ δ := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hδ0.le hn'
  have hHpos : 0 < ‖hh.memLp.toLp _‖ := by
    have h1 := norm_sub_norm_le (hg.toLp g) (hh.memLp.toLp _)
    rw [norm_sub_rev] at h1
    have : δ ≤ ‖hg.toLp g‖ / 2 := min_le_right _ _
    linarith
  set c := ‖hg.toLp g‖ / ‖hh.memLp.toLp _‖ with hc
  have hc0 : 0 ≤ c := by positivity
  have hcn : ‖c • hh.memLp.toLp _‖ = ‖hg.toLp g‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc0, hc, div_mul_cancel₀ _ hHpos.ne']
  have hf := hh.const_mul c
  have e : hf.memLp.toLp _ = c • hh.memLp.toLp _ := (MemLp.toLp_const_smul c hh.memLp).symm ▸ rfl
  refine ⟨_, hf, fun z hz => by rw [Set.indicator_of_notMem hz, mul_zero], ?_, ?_⟩
  · have h1 : ‖hf.memLp.toLp _ - hg.toLp g‖ ≤ ε := by
      rw [e]
      have h2 : ‖c • hh.memLp.toLp _ - hh.memLp.toLp _‖ ≤ δ := by
        have : c • hh.memLp.toLp _ - hh.memLp.toLp _ = (c - 1) • hh.memLp.toLp _ := by
          rw [sub_smul, one_smul]
        have h3 : |c - 1| * ‖hh.memLp.toLp _‖ = |‖hg.toLp g‖ - ‖hh.memLp.toLp _‖| := by
          rw [← abs_of_pos hHpos, ← abs_mul, abs_of_pos hHpos, sub_mul, one_mul, hc,
            div_mul_cancel₀ _ hHpos.ne']
        rw [this, norm_smul, Real.norm_eq_abs, h3, abs_sub_comm]
        exact (abs_norm_sub_norm_le _ _).trans hd
      calc _ = ‖(c • hh.memLp.toLp _ - hh.memLp.toLp _) + (hh.memLp.toLp _ - hg.toLp g)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ δ + δ := (norm_add_le _ _).trans (add_le_add h2 hd)
        _ ≤ ε := by linarith [min_le_left (ε / 2) (‖hg.toLp g‖ / 2)]
    rw [← MemLp.toLp_sub, Lp.norm_toLp] at h1
    exact (ENNReal.le_ofReal_iff_toReal_le (hf.memLp.sub hg).eLpNorm_ne_top hε.le).2 h1
  · rw [← norm_sq_toLp hf.memLp, ← norm_sq_toLp hg, e, hcn]

/-- Two unit filters that agree up to time `x₀` are close to two unit step functions that agree up
to time `x₀`. -/
theorem exists_step_pair {g g' : Channel lam × ℝ → ℝ} (hg : IsUnitFilter lam g)
    (hg' : IsUnitFilter lam g') {x₀ : ℝ} (hx : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hgg : ∀ᵐ z ∂clockMeasure lam, z.2 ≤ x₀ → g z = g' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ f f', IsStepFun f ∧ IsStepFun f' ∧ IsUnitFilter lam f ∧ IsUnitFilter lam f' ∧
      (∀ z, z.2 ≤ x₀ → f z = f' z) ∧
      eLpNorm (fun z => f z - g z) 2 (clockMeasure lam) ≤ ENNReal.ofReal ε ∧
      eLpNorm (fun z => f' z - g' z) 2 (clockMeasure lam) ≤ ENNReal.ofReal ε := by
  set B : Set (Channel lam × ℝ) := {z | z.2 ≤ x₀} with hB
  have hBm : MeasurableSet B := measurable_snd measurableSet_Iic
  have hB1 : (∀ z, z ∈ B ↔ z.2 ≤ x₀) := fun _ => Iff.rfl
  have hB2 : ∀ z, z ∈ Bᶜ ↔ x₀ < z.2 := fun z => by simp [hB]
  have split : ∀ k : Channel lam × ℝ → ℝ, MemLp k 2 (clockMeasure lam) →
      ∫ z, k z ^ 2 ∂clockMeasure lam = ∫ z, B.indicator k z ^ 2 ∂clockMeasure lam +
        ∫ z, Bᶜ.indicator k z ^ 2 ∂clockMeasure lam := by
    intro k hk
    rw [← integral_add (hk.indicator hBm.nullMeasurableSet).integrable_sq
      (hk.indicator hBm.compl.nullMeasurableSet).integrable_sq]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ B
    · simp [hz]
    · simp [hz]
  obtain ⟨e, he, heB, hen, hes⟩ := exists_step_exact (hg.1.indicator hBm.nullMeasurableSet) hx B (Or.inl hB1)
    (fun z hz => Set.indicator_of_notMem hz _) (half_pos hε)
  have late : ∀ k : Channel lam × ℝ → ℝ, IsUnitFilter lam k →
      (∀ᵐ z ∂clockMeasure lam, z.2 ≤ x₀ → g z = k z) →
      ∃ l : Channel lam × ℝ → ℝ, (∀ z ∈ B, l z = 0) ∧ IsStepFun (fun z => e z + l z) ∧
        IsUnitFilter lam (fun z => e z + l z) ∧
        eLpNorm (fun z => e z + l z - k z) 2 (clockMeasure lam) ≤ ENNReal.ofReal ε := by
    intro k hk hgk
    obtain ⟨l, hl, hlB, hln, hls⟩ := exists_step_exact (hk.1.indicator hBm.compl.nullMeasurableSet) hx Bᶜ (Or.inr hB2)
      (fun z hz => Set.indicator_of_notMem hz _) (half_pos hε)
    have hlB' : ∀ z ∈ B, l z = 0 := fun z hz => hlB z (fun h => h hz)
    refine ⟨l, hlB', he.add hl, ⟨(he.add hl).memLp, ?_⟩, ?_⟩
    · rw [← hk.2, split k hk.1]
      have h1 : ∫ z, B.indicator k z ^ 2 ∂clockMeasure lam =
          ∫ z, B.indicator g z ^ 2 ∂clockMeasure lam := by
        refine integral_congr_ae ?_
        filter_upwards [hgk] with z hz
        by_cases hzB : z ∈ B
        · simp only [Set.indicator_of_mem hzB, hz hzB]
        · simp only [Set.indicator_of_notMem hzB]
      rw [h1, ← hes, ← hls, ← integral_add he.memLp.integrable_sq hl.memLp.integrable_sq]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ B
      · simp [hlB' z hz]
      · simp [heB z hz]
    · have h1 : eLpNorm (fun z => e z + l z - k z) 2 (clockMeasure lam) =
          eLpNorm ((fun z => e z - B.indicator g z) + fun z => l z - Bᶜ.indicator k z) 2
            (clockMeasure lam) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hgk] with z hz
        by_cases hzB : z ∈ B
        · simp [hzB, hz hzB, hlB' z hzB]
        · simp [hzB, heB z hzB]
      rw [h1]
      refine (eLpNorm_add_le one_le_two).trans ?_
      refine (add_le_add hen hln).trans ?_
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  obtain ⟨l, hl0, hl1, hl2, hl3⟩ := late g hg (ae_of_all _ fun _ _ => rfl)
  obtain ⟨l', hl0', hl1', hl2', hl3'⟩ := late g' hg' hgg
  exact ⟨_, _, hl1, hl1', hl2, hl2', fun z hz => by simp only [hl0 z hz, hl0' z hz], hl3, hl3'⟩

theorem tendsto_of_le_ofReal {f : ℕ → ℝ≥0∞} (h : ∀ k : ℕ, f k ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1))) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) h
  have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using this

end ConditionalDriftTestPower.Filters
