/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.DyadicLimit
public import ConditionalDriftTestPower.GaussianIsometry
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Continuous modification of a pre-Brownian motion

Fourth moments of the dyadic increments and the Borel-Cantelli lemma give a modification with
almost surely continuous paths.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-- The fourth moment of the standard normal law. -/
noncomputable def normalFourth : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1

theorem fourth_moment {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {D : Ω → ℝ} {v : ℝ≥0}
    (hD : HasLaw D (gaussianReal 0 v) P) :
    Integrable (fun ω => D ω ^ 4) P ∧ ∫ ω, D ω ^ 4 ∂P = normalFourth * (v : ℝ) ^ 2 := by
  have h4 : ∀ w : ℝ≥0, Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 w) := fun w => by
    have := (memLp_id_gaussianReal' (μ := 0) (v := w) 4 (by simp)).integrable_norm_pow
      (by norm_num)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [id, Real.norm_eq_abs]
    exact (Even.pow_abs (by decide : Even 4) x)
  have hm : (gaussianReal 0 1).map (fun x => √(v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  constructor
  · have := h4 v
    rw [← hD.map_eq] at this
    exact this.comp_aemeasurable hD.aemeasurable
  · have h1 : ∫ ω, D ω ^ 4 ∂P = ∫ x, x ^ 4 ∂gaussianReal 0 v := by
      rw [← hD.map_eq, integral_map hD.aemeasurable (by fun_prop)]
    rw [h1, ← hm, integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_pow]
    rw [integral_const_mul, normalFourth, mul_comm]
    congr 1
    calc √(v : ℝ) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 := by ring
      _ = (v : ℝ) ^ 2 := by rw [Real.sq_sqrt v.coe_nonneg]

/-- The increment of `X` over the dyadic interval with index `k` at level `n`. -/
noncomputable def dyadicIncrement {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  X (((k : ℝ≥0) + 1) / 2 ^ n) ω - X ((k : ℝ≥0) / 2 ^ n) ω

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

theorem dyadicIncrement_law (hX : IsPreBrownianReal X P) (n k : ℕ) :
    HasLaw (dyadicIncrement X n k) (gaussianReal 0 (1 / 2 ^ n)) P := by
  have h := hX.hasLaw_sub (((k : ℝ≥0) + 1) / 2 ^ n) ((k : ℝ≥0) / 2 ^ n)
  have e : nndist ((((k : ℝ≥0) + 1) / 2 ^ n : ℝ≥0) : ℝ) (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) =
      1 / 2 ^ n := by
    rw [← NNReal.coe_inj, coe_nndist, Real.dist_eq, NNReal.coe_div, NNReal.coe_div, ← sub_div]
    push_cast
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact e ▸ h

theorem normalFourth_nonneg : 0 ≤ normalFourth := integral_nonneg fun x => by positivity

theorem dyadicIncrement_tail [IsProbabilityMeasure P] (hX : IsPreBrownianReal X P) (n k : ℕ) :
    P.real {ω | (9 / 10 : ℝ) ^ n < |dyadicIncrement X n k ω|} ≤
      normalFourth * ((10 / 9 : ℝ) ^ 4 / 4) ^ n := by
  obtain ⟨hi, he⟩ := fourth_moment (dyadicIncrement_law hX n k)
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => by positivity) hi
    (((9 / 10 : ℝ) ^ n) ^ 4)
  rw [he] at hmk
  have hsub : P.real {ω | (9 / 10 : ℝ) ^ n < |dyadicIncrement X n k ω|} ≤
      P.real {ω | ((9 / 10 : ℝ) ^ n) ^ 4 ≤ dyadicIncrement X n k ω ^ 4} := by
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    have h1 : (9 / 10 : ℝ) ^ n < |dyadicIncrement X n k ω| := hω
    show ((9 / 10 : ℝ) ^ n) ^ 4 ≤ dyadicIncrement X n k ω ^ 4
    rw [← Even.pow_abs (by decide : Even 4) (dyadicIncrement X n k ω)]
    gcongr
  have hpos : (0 : ℝ) < ((9 / 10 : ℝ) ^ n) ^ 4 := by positivity
  refine hsub.trans (((le_div_iff₀' hpos).2 hmk).trans (le_of_eq ?_))
  have e1 : ((9 / 10 : ℝ) ^ n) ^ 4 = ((9 / 10 : ℝ) ^ 4) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
  have e2 : (((1 / 2 ^ n : ℝ≥0) : ℝ)) ^ 2 = (1 / 4 : ℝ) ^ n := by
    push_cast
    rw [← one_div_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [e1, e2, mul_div_assoc, ← div_pow]
  norm_num

/-- Some dyadic increment before time `n` is large. -/
def largeIncrement (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range (n * 2 ^ n), {ω | (9 / 10 : ℝ) ^ n < |dyadicIncrement X n k ω|}

theorem largeIncrement_le [IsProbabilityMeasure P] (hX : IsPreBrownianReal X P) (n : ℕ) :
    P (largeIncrement X n) ≤
      ENNReal.ofReal (normalFourth * (n * ((10 / 9 : ℝ) ^ 4 / 2) ^ n)) := by
  have h1 : P.real (largeIncrement X n) ≤ ∑ k ∈ Finset.range (n * 2 ^ n),
      normalFourth * ((10 / 9 : ℝ) ^ 4 / 4) ^ n :=
    (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun k _ => dyadicIncrement_tail hX n k)
  rw [← ofReal_measureReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have : ((10 / 9 : ℝ) ^ 4 / 2) ^ n = 2 ^ n * ((10 / 9 : ℝ) ^ 4 / 4) ^ n := by
    rw [← mul_pow]; norm_num
  rw [this]
  ring

theorem ae_small_increments [IsProbabilityMeasure P] (hX : IsPreBrownianReal X P) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k < n * 2 ^ n,
      |X (((k : ℝ≥0) + 1) / 2 ^ n) ω - X ((k : ℝ≥0) / 2 ^ n) ω| ≤ (9 / 10 : ℝ) ^ n := by
  have hs : Summable fun n : ℕ => normalFourth * ((n : ℝ) * ((10 / 9 : ℝ) ^ 4 / 2) ^ n) := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := ((10 / 9 : ℝ) ^ 4 / 2)) (by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num)
    simpa using this.mul_left normalFourth
  have hsum : ∑' n, P (largeIncrement X n) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum (largeIncrement_le hX))
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 hω
  refine ⟨n₀, fun n h k hk => ?_⟩
  by_contra hcon
  exact hn n h (Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, not_le.1 hcon⟩)

theorem tendsto_dyadicBefore (t : ℝ≥0) : Tendsto (fun n => dyadicBefore n t) atTop (𝓝 t) := by
  have hz : Tendsto (fun n : ℕ => (t : ℝ) - (1 / 2 : ℝ) ^ n) atTop (𝓝 (t : ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hz tendsto_const_nhds
    (fun n => ?_) (fun n => ?_)
  · have h5 : t * 2 ^ n < (⌊t * 2 ^ n⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one _
    have h6 : (t : ℝ) * 2 ^ n < (⌊t * 2 ^ n⌋₊ : ℝ) + 1 := by exact_mod_cast h5
    have h7 : (0 : ℝ) < 2 ^ n := by positivity
    show (t : ℝ) - (1 / 2) ^ n ≤ ((dyadicBefore n t : ℝ≥0) : ℝ)
    simp only [dyadicBefore]
    push_cast
    rw [div_pow, one_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ h7]
    exact h6.le
  · have h5 : (⌊t * 2 ^ n⌋₊ : ℝ≥0) ≤ t * 2 ^ n := Nat.floor_le (by positivity)
    have h6 : dyadicBefore n t ≤ t := by
      simp only [dyadicBefore]
      exact div_le_of_le_mul₀ (by positivity) (by positivity) h5
    exact_mod_cast h6

theorem eLpNorm_increment (hX : IsPreBrownianReal X P) (s t : ℝ≥0) :
    eLpNorm (X s - X t) 2 P = ENNReal.ofReal √(dist (s : ℝ) (t : ℝ)) := by
  have hl := hX.hasLaw_sub s t
  have hmem : MemLp (X s - X t) 2 P := hl.hasGaussianLaw.memLp_two
  have h5 := norm_sq_toLp hmem
  have h6 : ∫ ω, (X s - X t) ω ^ 2 ∂P = dist (s : ℝ) (t : ℝ) := by
    have h7 := integral_map (μ := P) hl.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [hl.map_eq] at h7
    rw [← h7]
    have h8 := variance_id_gaussianReal (μ := 0) (v := nndist (s : ℝ) (t : ℝ))
    rw [variance_eq_integral (by fun_prop)] at h8
    simpa using h8
  rw [h6, Lp.norm_toLp] at h5
  rw [← h5, Real.sqrt_sq ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]

theorem tendsto_eLpNorm_dyadic (hX : IsPreBrownianReal X P) (t : ℝ≥0) :
    Tendsto (fun n => eLpNorm (X (dyadicBefore n t) - X t) 2 P) atTop (𝓝 0) := by
  simp only [eLpNorm_increment hX]
  have hc : Continuous fun s : ℝ≥0 => ENNReal.ofReal √(dist (s : ℝ) (t : ℝ)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have := (hc.tendsto t).comp (tendsto_dyadicBefore t)
  simpa [Function.comp_def] using this

/-- The upper limit of `X` along the last dyadic times at or before `t`. -/
noncomputable def dyadicModification (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limsup (fun n => X (dyadicBefore n t) ω) atTop

/-- Given a pre-Brownian motion with measurable coordinates on a probability space, there exists
a Brownian motion with measurable coordinates on the same space. The proof constructs it by
modifying the given process. -/
theorem exists_brownian_modification [IsProbabilityMeasure P] (hX : IsPreBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ IsBrownianReal Y P := by
  have hae := ae_small_increments hX
  refine ⟨dyadicModification X, fun t => Measurable.limsup fun n => hm _, ?_, ?_⟩
  · refine hX.congr fun t => ?_
    have h1 : TendstoInMeasure P (fun n => X (dyadicBefore n t)) atTop
        (dyadicModification X t) := by
      refine tendstoInMeasure_of_tendsto_ae (fun n => (hm _).aestronglyMeasurable) ?_
      filter_upwards [hae] with ω hω
      obtain ⟨n₀, h⟩ := hω
      exact (dyadic_limit (x := fun s => X s ω) h).1 t
    exact tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (tendsto_eLpNorm_dyadic hX t)) h1
  · filter_upwards [hae] with ω hω
    obtain ⟨n₀, h⟩ := hω
    exact (dyadic_limit (x := fun s => X s ω) h).2

end ConditionalDriftTestPower
