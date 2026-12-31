/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersPower

/-!
# The size constraint for null fields that depend on the channel alone
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞}

theorem finite_channels (lam : ℝ≥0∞) (k : ℕ) : {j : Channel lam | j.1 ≤ k}.Finite :=
  (Set.finite_Iic k).preimage Subtype.val_injective.injOn

/-- The channels up to `k`. -/
noncomputable def firstChannels (lam : ℝ≥0∞) (k : ℕ) : Finset (Channel lam) :=
  (finite_channels lam k).toFinset

/-- The function `a` of the channel, cut off to the channels up to `k` and the times in `(0, 1]`. -/
noncomputable def cutoff (a : Channel lam → ℝ) (k : ℕ) : Channel lam × ℝ → ℝ :=
  {z | z.1 ∈ firstChannels lam k ∧ z.2 ∈ Set.Ioc (0 : ℝ) 1}.indicator fun z => a z.1

theorem cutoff_mem (a : Channel lam → ℝ) (k : ℕ) (z : Channel lam × ℝ) :
    cutoff a k z = a z.1 ∨ cutoff a k z = 0 := by
  by_cases h : z ∈ {z : Channel lam × ℝ | z.1 ∈ firstChannels lam k ∧ z.2 ∈ Set.Ioc (0 : ℝ) 1}
  · exact Or.inl (Set.indicator_of_mem h _)
  · exact Or.inr (Set.indicator_of_notMem h _)

theorem abs_cutoff_le (a : Channel lam → ℝ) (k : ℕ) (z : Channel lam × ℝ) :
    |cutoff a k z| ≤ |a z.1| := by
  rcases cutoff_mem a k z with h | h <;> rw [h]
  simp

theorem isStep_cutoff (a : Channel lam → ℝ) (k : ℕ) :
    IsStep (firstChannels lam k) {0, 1} (cutoff a k) := isStep_const _ a

theorem unit_times : ∀ x ∈ ({0, 1} : Finset ℝ), x ∈ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp

theorem ae_cutoff_eq (a : Channel lam → ℝ) :
    ∀ᵐ z ∂clockMeasure lam, ∀ᶠ k in atTop, cutoff a k z = a z.1 := by
  filter_upwards [ae_time_mem lam] with z hz
  filter_upwards [eventually_ge_atTop z.1.1] with k hk
  have h1 : z.1 ∈ firstChannels lam k := by
    rw [firstChannels, Set.Finite.mem_toFinset]
    exact hk
  exact Set.indicator_of_mem (show z ∈ {z : Channel lam × ℝ | z.1 ∈ firstChannels lam k ∧
    z.2 ∈ Set.Ioc (0 : ℝ) 1} from ⟨h1, hz⟩) _

theorem measurable_channel (a : Channel lam → ℝ) :
    Measurable fun z : Channel lam × ℝ => a z.1 :=
  (Measurable.of_discrete (f := a)).comp measurable_fst

theorem memLp_channel {a : Channel lam → ℝ} {C : ℝ} (ha : ∀ j, |a j| ≤ C) :
    MemLp (fun z : Channel lam × ℝ => a z.1) 2 (clockMeasure lam) :=
  MemLp.of_bound (measurable_channel a).aestronglyMeasurable C (ae_of_all _ fun z => ha z.1)

theorem tendsto_cutoff_sq {a : Channel lam → ℝ} {C : ℝ} (ha : ∀ j, |a j| ≤ C) :
    Tendsto (fun k => ∫ z, cutoff a k z ^ 2 ∂clockMeasure lam) atTop
      (𝓝 (∫ z, a z.1 ^ 2 ∂clockMeasure lam)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C ^ 2)
    (fun k => (((isStep_cutoff a k).memLp unit_times).aestronglyMeasurable.pow 2))
    (integrable_const _) (fun k => ae_of_all _ fun z => ?_) ?_
  · rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_cutoff_le a k z).trans (ha z.1)) 2
  · filter_upwards [ae_cutoff_eq a] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with k hk
    rw [hk]

theorem tendsto_cutoff_sub {a : Channel lam → ℝ} {C : ℝ} (ha : ∀ j, |a j| ≤ C) :
    Tendsto (fun k => ∫ z, (cutoff a k z - a z.1) ^ 2 ∂clockMeasure lam) atTop (𝓝 0) := by
  rw [← integral_zero (Channel lam × ℝ) ℝ (μ := clockMeasure lam)]
  refine tendsto_integral_of_dominated_convergence (fun _ => C ^ 2)
    (fun k => ((((isStep_cutoff a k).memLp unit_times).sub
      (memLp_channel ha)).aestronglyMeasurable.pow 2))
    (integrable_const _) (fun k => ae_of_all _ fun z => ?_) ?_
  · rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rcases cutoff_mem a k z with h | h <;> rw [h]
    · simpa using (abs_nonneg _).trans (ha z.1)
    · simpa using ha z.1
  · filter_upwards [ae_cutoff_eq a] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with k hk
    rw [hk]; simp

/-- A feasible test has mean at most `α` under the density of every pair of bounded fields that
depend on the channel alone, the first one within the drift bounds. -/
theorem feasible_channel_le {α ζ : ℝ} {f : S.Ω → ℝ} (hf : S.IsFeasible α ζ lam f)
    {a d : Channel lam → ℝ} {C : ℝ} (ha : ∀ j, |a j| ≤ C) (hd : ∀ j, |d j| ≤ C)
    (haζ : ∀ j : Channel lam, |a j| ≤ driftBound ζ lam j.1) :
    ∫ ω, f ω * expDensity S lam (pairField (fun z => a z.1) fun z => d z.1) ω ∂S.P ≤ α := by
  obtain ⟨hfm, h01, hsize⟩ := hf
  have hfm' : AEStronglyMeasurable f S.P := (hfm.mono (pathSigma_le S lam) le_rfl).aestronglyMeasurable
  have hag := fun k => (isStep_cutoff a k).memLp unit_times
  have hdg := fun k => (isStep_cutoff d k).memLp unit_times
  have ham := memLp_channel ha
  have hdm := memLp_channel hd
  set n := pairField (fun z : Channel lam × ℝ => a z.1) fun z => d z.1 with hn
  have hnm : MemLp n 2 (chanMeasure lam) := memLp_pairField ham hdm
  have hkm := fun k => memLp_pairField (hag k) (hdg k)
  have ht : Tendsto (fun k => eLpNorm (fun ω => wint S lam (pairField (cutoff a k) (cutoff d k)) ω -
      wint S lam n ω) 2 S.P) atTop (𝓝 0) := by
    have h1 := (tendsto_cutoff_sub ha).add (tendsto_cutoff_sub hd)
    have h2 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto _).comp h1)
    simp only [add_zero, Real.sqrt_zero, ENNReal.ofReal_zero] at h2
    refine h2.congr fun k => ?_
    have h3 : MemLp (fun z => cutoff a k z - a z.1) 2 (clockMeasure lam) := (hag k).sub ham
    have h4 : MemLp (fun z => cutoff d k z - d z.1) 2 (clockMeasure lam) := (hdg k).sub hdm
    rw [eLpNorm_wint_sub (hkm k) hnm, hn, pairField_sub,
      eLpNorm_eq_sqrt (memLp_pairField h3 h4), integral_pair_sq h3 h4]
    rfl
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (f := fun k => ⇑(wint S lam (pairField (cutoff a k) (cutoff d k)))) (g := wint S lam n)
    two_ne_zero ht).exists_seq_tendsto_ae
  have hsq : Tendsto (fun k => ∫ z, pairField (cutoff a (ns k)) (cutoff d (ns k)) z ^ 2
      ∂chanMeasure lam) atTop (𝓝 (∫ z, n z ^ 2 ∂chanMeasure lam)) := by
    rw [hn, integral_pair_sq ham hdm]
    refine (((tendsto_cutoff_sq ha).add (tendsto_cutoff_sq hd)).comp hns.tendsto_atTop).congr
      fun k => ?_
    rw [integral_pair_sq (hag _) (hdg _)]
    rfl
  obtain ⟨p, hp⟩ := exists_grid {0, 1} unit_times
  have hZ : ∀ k, ∫ ω, f ω * expDensity S lam (pairField (cutoff a k) (cutoff d k)) ω ∂S.P ≤ α := by
    intro k
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hsize
      (detField S p (firstChannels lam k) (cutoff a k))
      (detField S p (firstChannels lam k) (cutoff d k)) (detField_isBounded fun z =>
        (abs_cutoff_le a k z).trans (haζ z.1)))
    filter_upwards [nullDensity_detField (S := S) unit_times (isStep_cutoff a k)
      (isStep_cutoff d k) hp] with ω h
    rw [h, expDensity]
  have hi : ∀ {h : Score × Channel lam × ℝ → ℝ}, MemLp h 2 (chanMeasure lam) →
      Integrable (fun ω => f ω * expDensity S lam h ω) S.P := fun hh =>
    (integrable_expDensity hh).bdd_mul (c := 1) hfm' (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 ω).1]; exact (h01 ω).2)
  refine integral_le_of_ae_tendsto
    (G := fun k ω => f ω * expDensity S lam (pairField (cutoff a (ns k)) (cutoff d (ns k))) ω)
    (fun ω => mul_nonneg (h01 ω).1 (Real.exp_pos _).le) (hi hnm).aestronglyMeasurable
    (fun k ω => mul_nonneg (h01 ω).1 (Real.exp_pos _).le) (fun k => hi (hkm _)) (fun k => hZ _) ?_
  filter_upwards [hae] with ω h ε hε
  have h1 : Tendsto (fun k => f ω * expDensity S lam (pairField (cutoff a (ns k))
      (cutoff d (ns k))) ω) atTop (𝓝 (f ω * expDensity S lam n ω)) :=
    ((Real.continuous_exp.tendsto _).comp (h.sub (hsq.div_const 2))).const_mul _
  exact (h1.eventually (lt_mem_nhds (by linarith : f ω * expDensity S lam n ω - ε < _))).mono
    fun k hk => hk.le

end ConditionalDriftTestPower.Filters
