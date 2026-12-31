/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Blocks
public import ConditionalDriftTestPower.Kernels

/-!
# Trading with a solvency check
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {R : Set ℝ} {lam : ℝ≥0∞} {J : Type*} (s : Finset J) (b : J → Block lam)

/-! ### Positions, gains and capital -/

/-- The position at step `t`: the sum of the coefficients of the blocks, passed through the gate. -/
noncomputable def position {m n : ℕ} (g : Score → R → ℝ) (δ : ℝ) (ω : Record R m n)
    (t : ℕ) : ℝ := gate δ ω t * ∑ j ∈ s, (b j).step g ω t

/-- The gain at step `t`: the position times the standardized price change, less its cost. -/
noncomputable def gain {m n : ℕ} (g : Score → R → ℝ) (v ζ δ : ℝ) (ω : Record R m n)
    (t : ℕ) : ℝ :=
  if h : t < n then position s b g δ ω t * (priceChange ⟨t, h⟩ ω / √(v)) -
    driftCap ζ m n * |position s b g δ ω t| / 2 *
      (1 + priceChange ⟨t, h⟩ ω ^ 2 / v) else 0

/-- The capital before step `t`. Trading stops for good once the capital is below `η`. -/
noncomputable def capital {m n : ℕ} (g : Score → R → ℝ) (v α ζ δ η : ℝ) (ω : Record R m n) :
    ℕ → ℝ
  | 0 => α + 2 * η
  | t + 1 => capital g v α ζ δ η ω t +
      if η ≤ capital g v α ζ δ η ω t then gain s b g v ζ δ ω t else 0

variable {m n : ℕ} {g : Score → R → ℝ} {v α ζ δ η : ℝ}

theorem pastDep_position (hg : ∀ a, Fine (g a)) (t : ℕ) :
    PastDep t fun ω : Record R m n => position s b g δ ω t :=
  (pastDep_gate δ t).comp₂ (PastDep.sum fun j _ => (b j).pastDep_step hg t) fun x y => x * y

theorem pastDep_priceChange (t : Fin n) :
    PastDep (t + 1) fun ω : Record R m n => priceChange t ω :=
  (pastDep_step t (Nat.lt_succ_self _)).comp fun a => ((a.1 : ℤ) : ℝ) * (a.2 : ℝ)

theorem pastDep_gain (hg : ∀ a, Fine (g a)) (t : ℕ) : PastDep (t + 1) fun ω : Record R m n => gain s b g v ζ δ ω t := by
  unfold gain
  split_ifs with h
  · exact ((pastDep_position s b hg t).mono (Nat.le_succ t)).comp₂ (pastDep_priceChange ⟨t, h⟩)
      fun x y => x * (y / √(v)) - driftCap ζ m n * |x| / 2 *
        (1 + y ^ 2 / v)
  · exact PastDep.const 0

theorem pastDep_capital (hg : ∀ a, Fine (g a)) (t : ℕ) :
    PastDep t fun ω : Record R m n => capital s b g v α ζ δ η ω t := by
  induction t with
  | zero => exact PastDep.const _
  | succ t ih =>
    exact (ih.mono (Nat.le_succ t)).comp₂ (pastDep_gain s b hg t) fun x y =>
      x + if η ≤ x then y else 0

theorem fine_position (hg : ∀ a, Fine (g a)) (δ : ℝ) (t : ℕ) :
    Fine fun ω : Record R m n => position s b g δ ω t :=
  (fine_gate δ t measurable_id).mul (Fine.sum s fun j _ => (b j).fine_step' hg t measurable_id)

theorem measurable_gain (hg : ∀ a, Fine (g a)) (t : ℕ) :
    Measurable fun ω : Record R m n => gain s b g v ζ δ ω t := by
  have h1 := (fine_position (m := m) (n := n) s b hg δ t).1
  unfold gain
  split_ifs with h
  · have h2 := measurable_priceChange (R := R) (m := m) ⟨t, h⟩
    have h3 : Measurable fun ω : Record R m n => |position s b g δ ω t| :=
      continuous_abs.measurable.comp h1
    exact (h1.mul (h2.div_const _)).sub (((h3.const_mul _).div_const _).mul
      (((h2.pow_const 2).div_const _).const_add 1))
  · exact measurable_const

theorem abs_position_le (ω : Record R m n) (t : ℕ) :
    |position s b g δ ω t| ≤ blockBound s b * |score ω t| := by
  rw [position, abs_mul, abs_of_nonneg (gate_mem δ ω t).1, blockBound, Finset.sum_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gate_mem δ ω t).2).trans
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (b j).abs_step_le g ω t))

theorem abs_position_le' (hδ : 0 ≤ δ) (ω : Record R m n) (t : ℕ) :
    |position s b g δ ω t| ≤ blockBound s b * δ := by
  by_cases h : |score ω t| ≤ δ
  · exact (abs_position_le s b ω t).trans (mul_le_mul_of_nonneg_left h (blockBound_nonneg s b))
  · rw [position, gate, ite_eq_right h, zero_mul, abs_zero]
    exact mul_nonneg (blockBound_nonneg s b) hδ

/-- The gain of one step when the standardized magnitudes are at most `X`. -/
theorem abs_gain_le {X : ℝ} (hδ : 0 ≤ δ) (hv : 0 < v) (hX0 : 0 ≤ X)
    (hX : ∀ r : R, |(r : ℝ)| / √v ≤ X) (hκ0 : 0 ≤ driftCap ζ m n) (ω : Record R m n) (t : ℕ) :
    |gain s b g v ζ δ ω t| ≤ blockBound s b * (δ * (X + driftCap ζ m n * (1 + X ^ 2))) := by
  have hK := blockBound_nonneg s b
  unfold gain
  split_ifs with h
  · set x := priceChange ⟨t, h⟩ ω / √v with hx
    have h1 : |x| ≤ X := by
      have := hX (ω.2 ⟨t, h⟩).2
      rw [hx, priceChange, abs_div, abs_mul, abs_signValue, one_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
      exact this
    have h2 : priceChange ⟨t, h⟩ ω ^ 2 / v = x ^ 2 := by
      rw [hx, div_pow, Real.sq_sqrt hv.le]
    have h3 : x ^ 2 ≤ X ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 := abs_position_le' s b (g := g) hδ ω t
    set p := position s b g δ ω t
    have h5 : 0 ≤ X + driftCap ζ m n * (1 + X ^ 2) := by positivity
    rw [h2]
    calc _ ≤ |p * x| + |driftCap ζ m n * |p| / 2 * (1 + x ^ 2)| := abs_sub _ _
      _ = |p| * |x| + driftCap ζ m n * |p| / 2 * (1 + x ^ 2) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ driftCap ζ m n * |p| / 2 * (1 + x ^ 2))]
      _ ≤ |p| * X + driftCap ζ m n * |p| / 2 * (1 + X ^ 2) := by gcongr
      _ ≤ |p| * (X + driftCap ζ m n * (1 + X ^ 2)) := by
        have : 0 ≤ driftCap ζ m n * |p| * (1 + X ^ 2) := by positivity
        nlinarith
      _ ≤ (blockBound s b * δ) * (X + driftCap ζ m n * (1 + X ^ 2)) := by gcongr
      _ = _ := by ring
  · rw [abs_zero]; positivity

/-- A gain that is at most `η` in absolute value is measurable and bounded, when the factors are.
The next theorem uses this for the capital. -/
theorem fine_gain (hg : ∀ a, Fine (g a)) (hgain : ∀ (ω : Record R m n) t, |gain s b g v ζ δ ω t| ≤ η)
    (t : ℕ) : Fine fun ω : Record R m n => gain s b g v ζ δ ω t :=
  ⟨measurable_gain s b hg t, η, fun ω => hgain ω t⟩

theorem fine_capital (hg : ∀ a, Fine (g a))
    (hgain : ∀ (ω : Record R m n) t, |gain s b g v ζ δ ω t| ≤ η) (t : ℕ) :
    Fine fun ω : Record R m n => capital s b g v α ζ δ η ω t := by
  induction t with
  | zero => exact Fine.const _
  | succ t ih => exact ih.add (Fine.ite_le (Fine.const η) ih (fine_gain s b hg hgain t) (Fine.const 0))

theorem capital_nonneg (hα : 0 ≤ α) (hη : 0 ≤ η) (hg : ∀ (ω : Record R m n) t, |gain s b g v ζ δ ω t| ≤ η)
    (ω : Record R m n) (t : ℕ) : 0 ≤ capital s b g v α ζ δ η ω t := by
  induction t with
  | zero => show 0 ≤ α + 2 * η; positivity
  | succ t ih =>
    show 0 ≤ capital s b g v α ζ δ η ω t + if _ then _ else _
    split_ifs with h
    · linarith [(abs_le.1 (hg ω t)).1]
    · simpa using ih

/-- **No trade gains under a null law.** Let `ζ ≥ 0` and `v > 0`, and let `p` and `w ≥ 0` be bounded
measurable functions of the past. The gain `p X / √v` of the position `p`, less the cost
`κ |p| (1 + X² / v) / 2`, has mean at most zero under every null law when it is weighted by `w`. -/
theorem integral_trade_le (hζ : 0 ≤ ζ) {Q : Measure (Record R m n)} (hQ : IsNullLaw ζ Q)
    (t : Fin n) (hv : 0 < v) {w p : Record R m n → ℝ} (hw : PastDep t w) (fw : Fine w)
    (hw0 : ∀ ω, 0 ≤ w ω) (hp : PastDep t p) (fp : Fine p) :
    ∫ ω, w ω * (p ω * (priceChange t ω / √v) -
      driftCap ζ m n * |p ω| / 2 * (1 + priceChange t ω ^ 2 / v)) ∂Q ≤ 0 := by
  have hP := hQ.1
  have hκ : 0 ≤ driftCap ζ m n := div_nonneg hζ (Real.sqrt_nonneg _)
  have i2 : Integrable (fun ω => priceChange t ω ^ 2) Q := (hQ.2 t).1
  have i1 : Integrable (priceChange t) Q :=
    ((memLp_two_iff_integrable_sq (measurable_priceChange t).aestronglyMeasurable).2 i2).integrable
      one_le_two
  set e1 := Q[priceChange t | pastSigma t]
  set e2 := Q[fun ω => priceChange t ω ^ 2 | pastSigma t]
  have pull : ∀ (H f : Record R m n → ℝ), PastDep t H → Fine H → Integrable f Q →
      ∫ ω, H ω * f ω ∂Q = ∫ ω, H ω * (Q[f | pastSigma t]) ω ∂Q := fun H f hH fH hf => by
    have h := condExp_mul_of_stronglyMeasurable_left (μ := Q) (hH.measurable fH.1).stronglyMeasurable
      (fH.mul_integrable hf : Integrable (H * f) Q) hf
    calc _ = ∫ ω, (Q[H * f | pastSigma t]) ω ∂Q := (integral_condExp (pastSigma_le t)).symm
      _ = _ := integral_congr_ae h
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hH1 : PastDep t fun ω => w ω * p ω / √v := (hw.comp₂ hp fun x y => x * y / √v)
  have hH2 : PastDep t fun ω => w ω * (driftCap ζ m n * |p ω| / 2) :=
    hw.comp₂ hp fun x y => x * (driftCap ζ m n * |y| / 2)
  have hH3 : PastDep t fun ω => w ω * (driftCap ζ m n * |p ω| / 2) / v :=
    hH2.comp fun x => x / v
  have f1 : Fine fun ω => w ω * p ω / √v := (fw.mul fp).div_const _
  have f2 : Fine fun ω => w ω * (driftCap ζ m n * |p ω| / 2) :=
    fw.mul (((Fine.const _).mul fp.abs).div_const 2)
  have f3 : Fine fun ω => w ω * (driftCap ζ m n * |p ω| / 2) / v := f2.div_const v
  have e : ∀ ω, w ω * (p ω * (priceChange t ω / √v) -
      driftCap ζ m n * |p ω| / 2 * (1 + priceChange t ω ^ 2 / v)) =
      w ω * p ω / √v * priceChange t ω - w ω * (driftCap ζ m n * |p ω| / 2) / v *
        priceChange t ω ^ 2 - w ω * (driftCap ζ m n * |p ω| / 2) := fun ω => by ring
  simp only [e]
  have j1 := f1.mul_integrable i1
  have j3 := f3.mul_integrable i2
  have c1 : Integrable e1 Q := integrable_condExp
  have c2 : Integrable e2 Q := integrable_condExp
  have k1 := f1.mul_integrable c1
  have k3 := f3.mul_integrable c2
  have J : ∀ x y z : Record R m n → ℝ, Integrable x Q → Integrable y Q → Integrable z Q →
      ∫ ω, x ω - y ω - z ω ∂Q = ∫ ω, x ω ∂Q - ∫ ω, y ω ∂Q - ∫ ω, z ω ∂Q :=
    fun x y z hx hy hz => by
      rw [integral_sub (f := fun ω => x ω - y ω) (hx.sub hy) hz, integral_sub hx hy]
  rw [J _ _ _ j1 j3 (f2.integrable _),
    pull _ (priceChange t) hH1 f1 i1, pull _ (fun ω => priceChange t ω ^ 2) hH3 f3 i2,
    ← J _ _ _ k1 k3 (f2.integrable _)]
  refine integral_nonpos_of_ae ?_
  have h0 : 0 ≤ᵐ[Q] e2 := condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
  filter_upwards [(hQ.2 t).2, h0] with ω a1 a2
  show w ω * p ω / √v * e1 ω - w ω * (driftCap ζ m n * |p ω| / 2) / v * e2 ω -
    w ω * (driftCap ζ m n * |p ω| / 2) ≤ 0
  have h2 : 0 ≤ e2 ω := a2
  set y := √(e2 ω) / √v with hy
  have hy2 : y ^ 2 = e2 ω / v := by rw [hy, div_pow, Real.sq_sqrt h2, Real.sq_sqrt hv.le]
  have h3 : p ω * (e1 ω / √v) ≤ |p ω| * (driftCap ζ m n * y) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos hs, hy, ← mul_div_assoc (driftCap ζ m n)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a1 hs.le) (abs_nonneg _)
  have h4 : p ω * (e1 ω / √v) - driftCap ζ m n * |p ω| / 2 * (1 + e2 ω / v) ≤ 0 := by
    rw [← hy2]
    nlinarith [mul_nonneg (mul_nonneg hκ (abs_nonneg (p ω))) (sq_nonneg (y - 1))]
  calc _ = w ω * (p ω * (e1 ω / √v) - driftCap ζ m n * |p ω| / 2 * (1 + e2 ω / v)) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw0 ω) h4

/-- **Trading gains no capital under a null law.** If no single gain exceeds `η` in absolute value, the
mean capital under every null law is at most the initial capital `α + 2η`. -/
theorem integral_capital_le (hζ : 0 ≤ ζ) (hv : 0 < v) (hg : ∀ a, Fine (g a))
    (hgain : ∀ (ω : Record R m n) t, |gain s b g v ζ δ ω t| ≤ η)
    {Q : Measure (Record R m n)} (hQ : IsNullLaw ζ Q) (t : ℕ) :
    ∫ ω, capital s b g v α ζ δ η ω t ∂Q ≤ α + 2 * η := by
  have := hQ.1
  have fC := fun t => fine_capital (α := α) s b hg hgain t
  have fG := fun t => fine_gain s b hg hgain t
  induction t with
  | zero => simp [capital]
  | succ t ih =>
    have fI : Fine fun ω : Record R m n => if η ≤ capital s b g v α ζ δ η ω t then (1 : ℝ) else 0 :=
      Fine.ite_le (Fine.const η) (fC t) (Fine.const 1) (Fine.const 0)
    have e : ∀ ω : Record R m n, capital s b g v α ζ δ η ω (t + 1) = capital s b g v α ζ δ η ω t +
        (if η ≤ capital s b g v α ζ δ η ω t then 1 else 0) * gain s b g v ζ δ ω t := fun ω => by
      show capital s b g v α ζ δ η ω t + (if _ then _ else _) = _
      split_ifs <;> ring
    simp only [e]
    rw [integral_add ((fC t).integrable _) ((fI.mul (fG t)).integrable _)]
    suffices h : ∫ ω, (if η ≤ capital s b g v α ζ δ η ω t then 1 else 0) *
        gain s b g v ζ δ ω t ∂Q ≤ 0 by linarith
    by_cases ht : t < n
    · have hw' : PastDep t fun ω : Record R m n => if η ≤ capital s b g v α ζ δ η ω t then (1 : ℝ) else 0 :=
        (pastDep_capital s b hg t).comp fun y => if η ≤ y then 1 else 0
      have := integral_trade_le hζ hQ ⟨t, ht⟩ hv hw' fI (fun ω => by
        split_ifs <;> simp) (pastDep_position s b (δ := δ) hg t) (fine_position s b hg δ t)
      simpa only [gain, ht, dite_true] using this
    · simp [gain, ht]

theorem capital_frozen (ω : Record R m n) {t j : ℕ} (htj : t ≤ j)
    (h : capital s b g v α ζ δ η ω t < η) :
    capital s b g v α ζ δ η ω j = capital s b g v α ζ δ η ω t := by
  induction j, htj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    show capital s b g v α ζ δ η ω j + (if _ then _ else _) = _
    rw [ite_eq_right (by rw [ih]; exact not_le.2 h), add_zero, ih]

/-- Without a stop the capital is the initial capital plus all gains. -/
theorem capital_eq (ω : Record R m n) {j : ℕ} (h : η ≤ capital s b g v α ζ δ η ω j) :
    capital s b g v α ζ δ η ω j = α + 2 * η + ∑ t ∈ Finset.range j, gain s b g v ζ δ ω t := by
  induction j with
  | zero => simp [capital]
  | succ j ih =>
    have h1 : η ≤ capital s b g v α ζ δ η ω j := by
      by_contra h'
      have := capital_frozen s b ω (Nat.le_succ j) (not_le.1 h')
      rw [this] at h; exact h' h
    show capital s b g v α ζ δ η ω j + (if _ then _ else _) = _
    rw [ite_eq_left h1, ih h1, Finset.sum_range_succ]; ring

/-- **The chance of a stop.** If no single gain exceeds `η` in absolute value, then under every null
law `η` times the probability that the capital ends below `η` is at most the mean loss, below zero,
of `α` plus the gains of the strategy without stops. -/
theorem stop_le (hζ : 0 ≤ ζ) (hv : 0 < v) (hg : ∀ a, Fine (g a))
    (hgain : ∀ (ω : Record R m n) t, |gain s b g v ζ δ ω t| ≤ η) {Q : Measure (Record R m n)}
    (hQ : IsNullLaw ζ Q) :
    η * ∫ ω, (if η ≤ capital s b g v α ζ δ η ω n then 0 else 1) ∂Q ≤
      ∫ ω, max (-(α + ∑ t ∈ Finset.range n, gain s b g v ζ δ ω t)) 0 ∂Q := by
  have := hQ.1
  set I : Record R m n → ℕ → ℝ := fun ω t => if η ≤ capital s b g v α ζ δ η ω t then 0 else 1
  have fG := fun t => fine_gain s b hg hgain t
  have fI : ∀ t, Fine fun ω => I ω t := fun t =>
    Fine.ite_le (Fine.const η) (fine_capital s b hg hgain t) (Fine.const 0) (Fine.const 1)
  have hsum : ∀ (ω : Record R m n) (j : ℕ), α + 2 * η + ∑ t ∈ Finset.range j, gain s b g v ζ δ ω t =
      capital s b g v α ζ δ η ω j + ∑ t ∈ Finset.range j, I ω t * gain s b g v ζ δ ω t := by
    intro ω j
    induction j with
    | zero => simp [capital]
    | succ j ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]
      show _ = capital s b g v α ζ δ η ω j + (if _ then _ else _) + _
      simp only [I]
      split_ifs <;> ring
  have fS : Fine fun ω => ∑ t ∈ Finset.range n, I ω t * gain s b g v ζ δ ω t :=
    Fine.sum _ fun t _ => (fI t).mul (fG t)
  have fG' : Fine fun ω : Record R m n => ∑ t ∈ Finset.range n, gain s b g v ζ δ ω t :=
    Fine.sum _ fun t _ => fG t
  have hneg : ∫ ω, ∑ t ∈ Finset.range n, I ω t * gain s b g v ζ δ ω t ∂Q ≤ 0 := by
    rw [integral_finsetSum _ fun t _ => ((fI t).mul (fG t)).integrable _]
    refine Finset.sum_nonpos fun t ht => ?_
    have ht' := Finset.mem_range.1 ht
    have := integral_trade_le hζ hQ ⟨t, ht'⟩ hv (w := fun ω => I ω t)
      ((pastDep_capital s b hg t).comp fun x => if η ≤ x then (0 : ℝ) else 1) (fI t)
      (fun ω => by simp only [I]; split_ifs <;> simp)
      (pastDep_position s b (δ := δ) hg t) (fine_position s b hg δ t)
    simpa only [gain, ht', dite_true] using this
  have hIn : ∀ ω, ∑ t ∈ Finset.range n, I ω t * gain s b g v ζ δ ω t =
      I ω n * ∑ t ∈ Finset.range n, I ω t * gain s b g v ζ δ ω t := fun ω => by
    by_cases h : η ≤ capital s b g v α ζ δ η ω n
    · have h2 : ∀ t ∈ Finset.range n, I ω t * gain s b g v ζ δ ω t = 0 := fun t ht => by
        have : η ≤ capital s b g v α ζ δ η ω t := by
          by_contra h'
          have := capital_frozen s b ω (Finset.mem_range.1 ht).le (not_le.1 h')
          rw [this] at h; exact h' h
        simp [I, this]
      rw [Finset.sum_eq_zero h2, mul_zero]
    · simp [I, h]
  have pt : ∀ ω, η * I ω n + I ω n * ∑ t ∈ Finset.range n, I ω t * gain s b g v ζ δ ω t ≤
      max (-(α + ∑ t ∈ Finset.range n, gain s b g v ζ δ ω t)) 0 +
        2 * (∑ t ∈ Finset.range n, I ω t * gain s b g v ζ δ ω t) := fun ω => by
    rw [← hIn]
    have h1 := hsum ω n
    by_cases h : η ≤ capital s b g v α ζ δ η ω n
    · have h2 := hIn ω
      simp only [I, h, ite_true, zero_mul] at h2 ⊢
      rw [h2]; simp
    · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
      simp only [I, h, ite_false, mul_one] at h1 ⊢
      linarith [not_le.1 h]
  simp only [← hIn] at pt
  have f1 : Fine fun ω => η * I ω n := (Fine.const _).mul (fI n)
  have f2 : Fine fun ω : Record R m n =>
      max (-(α + ∑ t ∈ Finset.range n, gain s b g v ζ δ ω t)) 0 :=
    (((Fine.const α).add fG').neg).max (Fine.const 0)
  have f3 := (Fine.const (2 : ℝ)).mul fS
  have := integral_mono (μ := Q) ((f1.add fS).integrable _) ((f2.add f3).integrable _) pt
  rw [integral_add (f1.integrable _) (fS.integrable _),
    integral_add (f2.integrable _) (f3.integrable _), integral_const_mul,
    integral_const_mul] at this
  show η * ∫ ω, I ω n ∂Q ≤ _
  linarith

end ConditionalDriftTestPower
