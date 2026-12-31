/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.RecordLaw

/-!
# The likelihood ratio of the alternatives
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- For `0 ≤ θ < 1`, the posterior mean of the hidden sign of a word whose signed count is `T`:
`(r^T - 1) / (r^T + 1)` with `r = (1 + θ) / (1 - θ)`, which is `tanh (T artanh θ)`. -/
noncomputable def ratio (θ : ℝ) (T : ℤ) : ℝ :=
  (((1 + θ) / (1 - θ)) ^ T - 1) / (((1 + θ) / (1 - θ)) ^ T + 1)

theorem odds_pos {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : 0 < (1 + θ) / (1 - θ) :=
  div_pos (by linarith) (by linarith)

theorem ratio_neg (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) (T : ℤ) : ratio θ (-T) = -ratio θ T := by
  have hr := zpow_pos (odds_pos h0 h1) T
  unfold ratio
  rw [zpow_neg]
  generalize ((1 + θ) / (1 - θ)) ^ T = x at hr
  field_simp
  ring

theorem ratio_nat {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (k : ℕ) :
    0 ≤ ratio θ k ∧ ratio θ k ≤ θ * k ∧ θ * k - ratio θ k ≤ θ ^ 3 * k ^ 3 := by
  induction k with
  | zero => simp [ratio]
  | succ k ih =>
    obtain ⟨a, b, c⟩ := ih
    have hs : ratio θ ((k + 1 : ℕ) : ℤ) = (ratio θ k + θ) / (1 + θ * ratio θ k) := by
      have hr := zpow_pos (odds_pos h0 h1) (k : ℤ)
      have h2 : (0 : ℝ) < 1 - θ := by linarith
      unfold ratio
      rw [Nat.cast_succ, zpow_add₀ (odds_pos h0 h1).ne', zpow_one]
      generalize ((1 + θ) / (1 - θ)) ^ (k : ℤ) = x at hr
      have h3 : 0 < x * (1 + θ) + (1 - θ) := by positivity
      have h4 : (x + 1) + θ * (x - 1) ≠ 0 := by nlinarith
      have h5 : x + 1 ≠ 0 := by positivity
      rw [show x * ((1 + θ) / (1 - θ)) - 1 = (x * (1 + θ) - (1 - θ)) / (1 - θ) by field_simp,
        show x * ((1 + θ) / (1 - θ)) + 1 = (x * (1 + θ) + (1 - θ)) / (1 - θ) by field_simp,
        div_div_div_cancel_right₀ h2.ne',
        show (x - 1) / (x + 1) + θ = ((x - 1) + θ * (x + 1)) / (x + 1) by field_simp,
        show 1 + θ * ((x - 1) / (x + 1)) = ((x + 1) + θ * (x - 1)) / (x + 1) by field_simp,
        div_div_div_cancel_right₀ h5]
      congr 1 <;> ring
    set ρ := ratio θ k
    have hd : 0 < 1 + θ * ρ := by positivity
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [hs]
    push_cast
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ hd]
      nlinarith [mul_nonneg (mul_nonneg h0 a) (by positivity : 0 ≤ θ * ((k : ℝ) + 1))]
    · have e : ρ + θ - (ρ + θ) / (1 + θ * ρ) = θ * ρ * (ρ + θ) / (1 + θ * ρ) := by
        field_simp; ring
      have e2 : θ * ρ * (ρ + θ) / (1 + θ * ρ) ≤ θ * ρ * (ρ + θ) :=
        div_le_self (by positivity) (by nlinarith [mul_nonneg h0 a])
      have e3 : θ * ρ * (ρ + θ) ≤ θ * (θ * k) * (θ * k + θ) := by gcongr
      have e4 : θ * (θ * k) * (θ * k + θ) + θ ^ 3 * k ^ 3 ≤ θ ^ 3 * ((k : ℝ) + 1) ^ 3 := by
        have : 0 ≤ θ ^ 3 := by positivity
        nlinarith [mul_nonneg this (by positivity : (0 : ℝ) ≤ 2 * k ^ 2 + 2 * k + 1)]
      linarith

theorem abs_ratio_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (T : ℤ) : |ratio θ T| ≤ θ * |(T : ℝ)| := by
  obtain ⟨k, rfl | rfl⟩ := T.eq_nat_or_neg
  · obtain ⟨a, b, -⟩ := ratio_nat h0 h1 k
    rw [abs_of_nonneg a]; simpa using b
  · obtain ⟨a, b, -⟩ := ratio_nat h0 h1 k
    rw [ratio_neg θ h0 h1, abs_neg, abs_of_nonneg a]; simpa using b

theorem abs_ratio_sub_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (T : ℤ) :
    |ratio θ T - θ * T| ≤ θ ^ 3 * |(T : ℝ)| ^ 3 := by
  obtain ⟨k, rfl | rfl⟩ := T.eq_nat_or_neg
  · obtain ⟨a, b, c⟩ := ratio_nat h0 h1 k
    rw [abs_sub_comm, abs_of_nonneg (by push_cast; linarith)]; simpa using c
  · obtain ⟨a, b, c⟩ := ratio_nat h0 h1 k
    rw [ratio_neg θ h0 h1, show -ratio θ k - θ * ((-(k : ℤ) : ℤ) : ℝ) = θ * k - ratio θ k by
      push_cast; ring, abs_of_nonneg (by linarith)]
    simpa using c

theorem abs_ratio_le_one {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (T : ℤ) : |ratio θ T| ≤ 1 := by
  have hr := zpow_pos (odds_pos h0 h1) T
  unfold ratio
  generalize ((1 + θ) / (1 - θ)) ^ T = x at hr
  rw [abs_div, abs_of_pos (by linarith : 0 < x + 1), div_le_one (by linarith), abs_le]
  constructor <;> linarith

variable {R : Set ℝ} {m n : ℕ}

/-- The sign at position `p` as a real number. -/
def sgn (ω : Record R m n) (p : ℕ) : ℝ := ((lineSign ω p : ℤˣ) : ℤ)

theorem sgn_eq (ω : Record R m n) (p : ℕ) : sgn ω p = 1 ∨ sgn ω p = -1 := by
  rcases Int.units_eq_one_or (lineSign ω p) with e | e <;> simp [sgn, e]

theorem abs_sgn (ω : Record R m n) (p : ℕ) : |sgn ω p| = 1 := by
  rcases sgn_eq ω p with e | e <;> simp [e]

/-- The likelihood of the first `k` steps given the hidden signs. -/
noncomputable def partLik (θ : ℝ) (ω : Record R m n) (k : ℕ) (H : (Fin m → ℤˣ) → ℤˣ) : ℝ :=
  ∏ i ∈ Finset.range k, (1 + θ * ((((H (recWord ω i) : ℤˣ) : ℤ) : ℝ) * sgn ω (i + m)))

theorem hiddenLik_eq (θ : ℝ) (H : (Fin m → ℤˣ) → ℤˣ) (ω : Record R m n) :
    hiddenLik θ H ω = partLik θ ω n H := by
  rw [hiddenLik, partLik, Finset.prod_range]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [sgn, lineSign_step]
  push_cast
  rfl

theorem recWord_eq_iff (ω : Record R m n) (i t : ℕ) :
    recWord ω i = recWord ω t ↔ Matches (lineSign ω) m i t := by
  rw [funext_iff]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩

/-- Changing the hidden sign of one word from `-1` to `1` multiplies the likelihood by the odds to
the power of the signed count of that word. -/
theorem partLik_update {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (ω : Record R m n) (t k : ℕ)
    (H : (Fin m → ℤˣ) → ℤˣ) :
    partLik θ ω k (Function.update H (recWord ω t) 1) =
      ((1 + θ) / (1 - θ)) ^ (∑ i ∈ Finset.range k,
        if Matches (lineSign ω) m i t then ((lineSign ω (i + m) : ℤˣ) : ℤ) else 0) *
        partLik θ ω k (Function.update H (recWord ω t) (-1)) := by
  induction k with
  | zero => simp [partLik]
  | succ k ih =>
    have hr := odds_pos h0 h1
    have hd : (1 - θ) ≠ 0 := by linarith
    have hd' : (1 + θ) ≠ 0 := by linarith
    unfold partLik at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.sum_range_succ, zpow_add₀ hr.ne']
    by_cases hm : Matches (lineSign ω) m k t
    · rw [ite_eq_left hm, (recWord_eq_iff ω k t).2 hm, Function.update_self, Function.update_self, sgn]
      rcases Int.units_eq_one_or (lineSign ω (k + m)) with e | e
      · rw [e]; simp only [Units.val_one, zpow_one, Int.cast_one, Units.val_neg, Int.cast_neg]
        field_simp
        ring
      · rw [e]; simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg, zpow_neg, zpow_one]
        field_simp
        ring
    · have hw : recWord ω k ≠ recWord ω t := fun h => hm ((recWord_eq_iff ω k t).1 h)
      rw [ite_eq_right hm, Function.update_of_ne hw, Function.update_of_ne hw, zpow_zero]
      ring

theorem integral_partLik_mul {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (ω : Record R m n) (t : ℕ) :
    ∫ H, partLik θ ω t H * (((H (recWord ω t) : ℤˣ) : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin m → ℤˣ => signLaw 0) =
      ratio θ (wordSum (lineSign ω) m t) *
        ∫ H, partLik θ ω t H ∂(Measure.pi fun _ : Fin m → ℤˣ => signLaw 0) := by
  classical
  have hr := zpow_pos (odds_pos h0 h1) (wordSum (lineSign ω) m t)
  rw [integral_pi_update (fun _ : Fin m → ℤˣ => signLaw 0) (recWord ω t),
    integral_pi_update (fun _ : Fin m → ℤˣ => signLaw 0) (recWord ω t) (partLik θ ω t),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun H => ?_)
  show ∫ a, _ ∂signLaw 0 = _ * ∫ a, _ ∂signLaw 0
  rw [integral_signLaw_zero, integral_signLaw_zero, partLik_update h0 h1 ω t t H,
    Function.update_self, Function.update_self]
  unfold ratio
  change 0 < _ ^ (∑ i ∈ Finset.range t, _) at hr
  simp only [wordSum]
  generalize ((1 + θ) / (1 - θ)) ^ (∑ i ∈ Finset.range t,
    if Matches (lineSign ω) m i t then ((lineSign ω (i + m) : ℤˣ) : ℤ) else 0) = x at hr
  simp only [Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg]
  field_simp
  ring

/-! ### The conditional sign mean for every noise mean

The construction below covers `0 ≤ θ ≤ 1`, including `θ = 1`, where a past can have probability
zero. The drift is defined as zero at such pasts. -/

/-- The likelihood of the first `k` steps, averaged over the hidden signs. -/
noncomputable def avgLik (θ : ℝ) (k : ℕ) (ω : Record R m n) : ℝ :=
  ∫ H, partLik θ ω k H ∂(Measure.pi fun _ : Fin m → ℤˣ => signLaw 0)

/-- The conditional sign mean `d_t` as a function of the past. -/
noncomputable def drift (θ : ℝ) (t : ℕ) (ω : Record R m n) : ℝ :=
  θ * ((∫ H, partLik θ ω t H * (((H (recWord ω t) : ℤˣ) : ℤ) : ℝ)
    ∂(Measure.pi fun _ : Fin m → ℤˣ => signLaw 0)) / avgLik θ t ω)

theorem partLik_nonneg {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (ω : Record R m n) (k : ℕ)
    (H : (Fin m → ℤˣ) → ℤˣ) : 0 ≤ partLik θ ω k H :=
  Finset.prod_nonneg fun i _ => by
    have h1 : |θ * ((((H (recWord ω i) : ℤˣ) : ℤ) : ℝ) * sgn ω (i + m))| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_sgn, mul_one, abs_of_nonneg h.1]
      rcases Int.units_eq_one_or (H (recWord ω i)) with e | e <;> simp [e, h.2]
    linarith [(abs_le.1 h1).1]

theorem abs_integral_partLik_mul_le {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (ω : Record R m n) (t : ℕ) :
    |∫ H, partLik θ ω t H * (((H (recWord ω t) : ℤˣ) : ℤ) : ℝ)
      ∂(Measure.pi fun _ : Fin m → ℤˣ => signLaw 0)| ≤ avgLik θ t ω := by
  refine abs_integral_le_integral_abs.trans (integral_mono Integrable.of_finite
    Integrable.of_finite fun H => ?_)
  show |_ * _| ≤ _
  rw [abs_mul, abs_of_nonneg (partLik_nonneg h ω t H)]
  rcases Int.units_eq_one_or (H (recWord ω t)) with e | e <;> simp [e]

theorem avgLik_nonneg {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (ω : Record R m n) :
    0 ≤ avgLik θ t ω := (abs_nonneg _).trans (abs_integral_partLik_mul_le h ω t)

theorem abs_drift_le {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (ω : Record R m n) :
    |drift θ t ω| ≤ θ := by
  rw [drift, abs_mul, abs_of_nonneg h.1, abs_div, abs_of_nonneg (avgLik_nonneg h t ω)]
  exact mul_le_of_le_one_right h.1
    (div_le_one_of_le₀ (abs_integral_partLik_mul_le h ω t) (avgLik_nonneg h t ω))

theorem avgLik_zero (θ : ℝ) (ω : Record R m n) : avgLik θ 0 ω = 1 := by simp [avgLik, partLik]

/-- One more step multiplies the averaged likelihood by `1 + d_t S_t`. -/
theorem avgLik_succ {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (ω : Record R m n) :
    avgLik θ (k + 1) ω = avgLik θ k ω * (1 + drift θ k ω * sgn ω (k + m)) := by
  have e : ∀ H : (Fin m → ℤˣ) → ℤˣ, partLik θ ω (k + 1) H =
      partLik θ ω k H + θ * sgn ω (k + m) * (partLik θ ω k H *
        (((H (recWord ω k) : ℤˣ) : ℤ) : ℝ)) := fun H => by
    unfold partLik
    rw [Finset.prod_range_succ]; ring
  have h1 := abs_integral_partLik_mul_le h ω k
  have e2 : avgLik θ (k + 1) ω = avgLik θ k ω + θ * sgn ω (k + m) *
      ∫ H, partLik θ ω k H * (((H (recWord ω k) : ℤˣ) : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin m → ℤˣ => signLaw 0) := by
    simp only [avgLik, e]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
  rw [e2, drift]
  rcases (avgLik_nonneg h k ω).eq_or_lt with h0 | h0
  · rw [← h0] at h1 ⊢
    rw [abs_nonpos_iff.1 h1]; ring
  · field_simp

/-- **The likelihood as a product over the steps.** For `0 ≤ θ ≤ 1` the likelihood of the noise mean
`θ` relative to fair signs is the product of the factors `1 + d_t S_t`. -/
theorem mixLik_eq_prod_drift {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (ω : Record R m n) :
    mixLik θ ω = ∏ t ∈ Finset.range n, (1 + drift θ t ω * sgn ω (t + m)) := by
  have key : ∀ k, avgLik θ k ω = ∏ t ∈ Finset.range k, (1 + drift θ t ω * sgn ω (t + m)) :=
    fun k => by
      induction k with
      | zero => simp [avgLik_zero]
      | succ k ih => rw [Finset.prod_range_succ, ← ih, avgLik_succ h]
  rw [← key n, mixLik, avgLik]
  simp only [hiddenLik_eq]

theorem partLik_congr (θ : ℝ) {ω ω' : Record R m n} {k : ℕ}
    (h : ∀ p < k + m, lineSign ω p = lineSign ω' p) (H : (Fin m → ℤˣ) → ℤˣ) :
    partLik θ ω k H = partLik θ ω' k H :=
  Finset.prod_congr rfl fun i hi => by
    have hi := Finset.mem_range.1 hi
    have e : recWord ω i = recWord ω' i := funext fun j => h _ (by have := j.2; omega)
    rw [e, sgn, sgn, h _ (by omega)]

theorem drift_congr (θ : ℝ) {ω ω' : Record R m n} {t : ℕ}
    (h : ∀ p < t + m, lineSign ω p = lineSign ω' p) : drift θ t ω = drift θ t ω' := by
  have e : recWord ω t = recWord ω' t := funext fun j => h _ (by have := j.2; omega)
  simp only [drift, avgLik, partLik_congr θ h, e]

theorem pastDep_drift (θ : ℝ) (t : ℕ) : PastDep t fun ω : Record R m n => drift θ t ω :=
  fun ω ω' h1 h2 => drift_congr θ fun _ hp => pastDep_lineSign hp ω ω' h1 h2

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_drift (θ : ℝ) (t : ℕ) {A : Type*} [MeasurableSpace A] {g : A → Record R m n}
    (hg : Measurable g) : Fine fun a => drift θ t (g a) :=
  Fine.of_factors (measurable_signs.comp hg) fun _ _ h =>
    drift_congr θ fun p _ => congrFun (lineSign_congr h) p

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_drift' (θ : ℝ) (t : ℕ) : Fine (drift θ t : Record R m n → ℝ) :=
  fine_drift θ t measurable_id

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_sgn (p : ℕ) {A : Type*} [MeasurableSpace A] {g : A → Record R m n}
    (hg : Measurable g) : Fine fun a => sgn (g a) p :=
  fine_lineSign (fun s => ((s p : ℤ) : ℝ)) hg

/-- For `0 ≤ θ < 1`, the coefficient of `S_t` in the factor `1 + d_t S_t` of the likelihood. -/
noncomputable def likStep (θ : ℝ) (ω : Record R m n) (t : ℕ) : ℝ :=
  θ * ratio θ (wordSum (lineSign ω) m t)

theorem drift_eq_likStep {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (t : ℕ) (ω : Record R m n) :
    drift θ t ω = likStep θ ω t := by
  have hp : 0 < avgLik θ t ω := by
    induction t with
    | zero => rw [avgLik_zero]; exact one_pos
    | succ k ih =>
      rw [avgLik_succ ⟨h0, h1.le⟩]
      have h := abs_drift_le (m := m) (n := n) ⟨h0, h1.le⟩ k ω
      have h' : |drift θ k ω * sgn ω (k + m)| < 1 := by
        rw [abs_mul, abs_sgn, mul_one]; exact h.trans_lt h1
      exact mul_pos ih (by linarith [(abs_lt.1 h').1])
  rw [drift, integral_partLik_mul h0 h1, likStep]
  congr 1
  exact mul_div_cancel_right₀ _ hp.ne'

/-- For `0 ≤ θ < 1` the likelihood of the noise mean `θ` relative to fair
signs is the product of `1 + d_t S_t` with `d_t = θ tanh(T_t artanh θ)`. -/
theorem mixLik_eq_prod {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (ω : Record R m n) :
    mixLik θ ω = ∏ t ∈ Finset.range n, (1 + likStep θ ω t * sgn ω (t + m)) := by
  rw [mixLik_eq_prod_drift ⟨h0, h1.le⟩]
  exact Finset.prod_congr rfl fun t _ => by rw [drift_eq_likStep h0 h1]

theorem pastDep_likStep (θ : ℝ) (t : ℕ) : PastDep t fun ω : Record R m n => likStep θ ω t :=
  (pastDep_wordSum t).comp fun T => θ * ratio θ T

theorem mixLik_nonneg {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (ω : Record R m n) : 0 ≤ mixLik θ ω := by
  simp only [mixLik, hiddenLik_eq]
  exact integral_nonneg fun H => partLik_nonneg h ω n H

theorem integral_mixLik (ν : Measure R) [IsProbabilityMeasure ν] (τ : ℝ≥0) :
    ∫ ω, mixLik (noiseMean m n τ) ω ∂fairLaw m n ν = 1 := by
  have h := power_eq_mixLik (m := m) (n := n) ν (Fine.const 1) τ
  rw [power_const] at h
  simpa using h.symm

end ConditionalDriftTestPower
