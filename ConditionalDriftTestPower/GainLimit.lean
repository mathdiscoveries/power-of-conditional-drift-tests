/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Gains
public import ConditionalDriftTestPower.Outer

/-!
# Limits of the trading gains
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {lam : ℝ≥0∞} {J : Type*} (s : Finset J) (b : J → Block lam)

/-- The cost of a family of blocks: the sum over the blocks of `c_j |g| (A_j(hi) - A_j(lo))`, for a
block with coefficient `g` on `(lo, hi]` in channel `j`. Blocks that overlap are counted separately.
-/
noncomputable def blockCost (ζ : ℝ) (x : Elem lam → ℝ) : ℝ :=
  ∑ j ∈ s, driftBound ζ lam (b j).chan.1 * |(b j).coef x| * (b j).mass

theorem isCyl_blockCost (ζ : ℝ) : IsCyl (blockCost s b ζ) :=
  IsCyl.sum s fun j _ => (b j).cyl.comp
    (f := fun x => driftBound ζ lam (b j).chan.1 * |x| * (b j).mass) (by fun_prop)

theorem mass_nonneg (b : Block lam) : 0 ≤ b.mass :=
  sub_nonneg.2 (by exact_mod_cast clock_mono lam b.chan.1 b.lo.2.1 b.le b.hi.2.2)

theorem exists_blockCost_le {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |blockCost s b ζ x| ≤ C := by
  refine ⟨∑ j ∈ s, driftBound ζ lam (b j).chan.1 * (b j).bound * (b j).mass,
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (driftBound_nonneg hζ _ _)
      (b j).bound_nonneg) (mass_nonneg _), fun x => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (driftBound_nonneg hζ _ _),
    abs_of_nonneg (mass_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((b j).coef_le x)
    (driftBound_nonneg hζ _ _)) (mass_nonneg _)

variable {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {R : ι → Set ℝ} {νs : ∀ i, Measure (R i)}
  [∀ i, IsProbabilityMeasure (νs i)] {ρ : ℝ} {g : ∀ i, Score → R i → ℝ} {c : ι → ℝ}

theorem tendsto_driftCap (h : ClockRegime l m n lam) (ζ : ℝ) :
    Tendsto (fun i => driftCap ζ (m i) (n i)) l (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h.clock)

/-- At finite density the cost rate of a channel is its drift bound times the squared score. -/
theorem driftCap_mul_chanScore (ht : lam ≠ ⊤) (ζ : ℝ) (j : Channel lam) {m n : ℕ}
    (hh : 0 < pairClock m n) {R : Set ℝ} (ω : Record R m n) (t : ℕ) :
    driftCap ζ m n * |chanScore lam j.1 ω t| =
      driftBound ζ lam j.1 * chanScore lam j.1 ω t ^ 2 := by
  by_cases hs : Sel lam j.1 (wordSum (lineSign ω) m t)
  · have hT : (wordSum (lineSign ω) m t).natAbs = j.1 := hs.resolve_left ht
    have hT' : |(wordSum (lineSign ω) m t : ℝ)| = j.1 := by
      rw [← hT, Nat.cast_natAbs, Int.cast_abs]
    have hq := Real.sqrt_pos.2 hh
    have e : |chanScore lam j.1 ω t| = j.1 / √(pairClock m n) := by
      rw [chanScore, ite_eq_left hs, score, abs_div, hT', abs_of_pos hq]
    rw [← sq_abs, e, driftCap]
    have hj : (0 : ℝ) < j.1 := by exact_mod_cast j.2.1
    by_cases h0 : lam = 0
    · have : j.1 = 1 := j.2.2 (Or.inl h0)
      simp only [driftBound, h0, ite_true, this]
      field_simp; simp
    · simp only [driftBound, h0, ht, ite_false]
      field_simp
  · simp [chanScore, hs]

theorem small_block_clock (h : ClockRegime l m n lam) (νs : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (νs i)] (b : Block lam) :
    Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i),
      (elemCoef ω b.last t - elemCoef ω b.first t) ^ 2) - b.mass := by
  have h1 : Small l m n νs fun i ω => (∑ t ∈ Finset.range ⌊(n i : ℝ) * b.hi.1⌋₊,
      chanScore lam b.chan.1 ω t ^ 2) - (clock lam b.chan.1 b.hi.1 : ℝ) :=
    ⟨Eventually.of_forall fun i => of_shape, tendsto_chanClock h νs b.chan b.hi.2⟩
  have h2 : Small l m n νs fun i ω => (∑ t ∈ Finset.range ⌊(n i : ℝ) * b.lo.1⌋₊,
      chanScore lam b.chan.1 ω t ^ 2) - (clock lam b.chan.1 b.lo.1 : ℝ) :=
    ⟨Eventually.of_forall fun i => of_shape, tendsto_chanClock h νs b.chan b.lo.2⟩
  refine (h1.sub h2).congr fun i ω => ?_
  rw [← sum_ite_lt (floor_le b.hi.2.2 (n i)), ← sum_ite_lt (floor_le b.lo.2.2 (n i))]
  rw [Block.mass, sub_sub_sub_comm, ← Finset.sum_sub_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun t _ => ?_) rfl
  have hle : ⌊(n i : ℝ) * b.lo.1⌋₊ ≤ ⌊(n i : ℝ) * b.hi.1⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left b.le (n i).cast_nonneg)
  rw [Block.elemCoef_sub]
  by_cases h1 : t < ⌊(n i : ℝ) * b.hi.1⌋₊ <;> by_cases h2 : t < ⌊(n i : ℝ) * b.lo.1⌋₊
  · simp [h1, h2]
  · simp [h1, h2, not_lt.1 h2]
  · exact absurd (h2.trans_le hle) h1
  · simp [h1, h2]

theorem GateSmall.small {δ : ι → ℝ} (hδ : GateSmall l m n νs δ) : Small l m n νs fun i ω =>
    ∑ t ∈ Finset.range (n i), (1 - gate (δ i) ω t) * score ω t ^ 2 := by
  refine Small.of_nonneg (Eventually.of_forall fun i => of_shape) (Eventually.of_forall
    fun i ω => Finset.sum_nonneg fun t _ =>
      mul_nonneg (sub_nonneg.2 (gate_mem _ ω t).2) (sq_nonneg _)) (hδ.congr fun i => ?_)
  rw [integral_finsetSum]; try exact of_shape

/-- **The trading cost on the record.** -/
theorem small_cost (h : ClockRegime l m n lam) (hg : ∀ i a, Fine (g i a))
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hdis : BlocksDisjoint s b) (hprice : ∀ j ∈ s, (b j).kind = .price)
    {δ : ι → ℝ} (hδ : GateSmall l m n νs δ) :
    Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i),
      driftCap ζ (m i) (n i) * |position s b (g i) (δ i) ω t|) -
        blockCost s b ζ (recEval (g i) ω) := by
  have fp : ∀ i t, Fine fun ω : Record (R i) (m i) (n i) => position s b (g i) (δ i) ω t :=
    fun i t => fine_position s b (hg i) (δ i) t
  have fb : ∀ i, Fine fun ω : Record (R i) (m i) (n i) => blockCost s b ζ (recEval (g i) ω) :=
    fun i => (isCyl_blockCost s b ζ).fine (hg i) measurable_id
  have fZ : ∀ i, Fine fun ω : Record (R i) (m i) (n i) => (∑ t ∈ Finset.range (n i),
      driftCap ζ (m i) (n i) * |position s b (g i) (δ i) ω t|) -
        blockCost s b ζ (recEval (g i) ω) := fun i =>
    (Fine.sum _ fun t _ => (Fine.const _).mul (fp i t).abs).sub (fb i)
  by_cases ht : lam = ⊤
  · have h0 : ∀ x, blockCost s b ζ x = 0 := fun x =>
      Finset.sum_eq_zero fun j _ => by simp [driftBound, ht]
    have hd := (tendsto_dense_cost (ht ▸ h) νs).const_mul (ζ * blockBound s b)
    rw [mul_zero] at hd
    refine ⟨Eventually.of_forall fZ,
      squeeze_zero (fun i => integral_nonneg fun ω => abs_nonneg _) (fun i => ?_) hd⟩
    rw [← mul_assoc, Finset.mul_sum]
    have f1 := (fZ i).abs
    simp only [h0, sub_zero] at f1 ⊢
    calc _ ≤ ∫ ω, ∑ t ∈ Finset.range (n i), ζ * blockBound s b * (√(pairClock (m i) (n i)))⁻¹ *
          |score ω t| ∂fairLaw (m i) (n i) (νs i) := by
          refine integral_mono (f1.integrable _) of_shape fun ω => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          have hκ : 0 ≤ driftCap ζ (m i) (n i) := div_nonneg hζ (Real.sqrt_nonneg _)
          rw [abs_mul, abs_abs, abs_of_nonneg hκ]
          refine (mul_le_mul_of_nonneg_left (abs_position_le s b ω t) hκ).trans (le_of_eq ?_)
          rw [driftCap, div_eq_mul_inv]; ring
      _ = _ := by
          rw [integral_finsetSum] <;> try exact of_shape
          exact Finset.sum_congr rfl fun t _ => by rw [integral_const_mul]
  · -- finite density
    have fc : ∀ i j, Fine fun ω : Record (R i) (m i) (n i) => (b j).coef (recEval (g i) ω) :=
      fun i j => (b j).cyl.fine (hg i) measurable_id
    have h1 : Small l m n νs fun i ω => ∑ j ∈ s, driftBound ζ lam (b j).chan.1 *
        |(b j).coef (recEval (g i) ω)| * ((∑ t ∈ Finset.range (n i),
          (elemCoef ω (b j).last t - elemCoef ω (b j).first t) ^ 2) - (b j).mass) :=
      Small.sum s fun j _ => (small_block_clock h νs (b j)).bdd_mul
        (C := driftBound ζ lam (b j).chan.1 * (b j).bound)
        (Eventually.of_forall fun i => (Fine.const _).mul (fc i j).abs)
        (Eventually.of_forall fun i ω => by
          rw [abs_mul, abs_abs, abs_of_nonneg (driftBound_nonneg hζ _ _)]
          exact mul_le_mul_of_nonneg_left ((b j).coef_le _) (driftBound_nonneg hζ _ _))
    set M := ∑ j ∈ s, driftBound ζ lam (b j).chan.1 * (b j).bound with hM
    have fe : ∀ i j t, Fine fun ω : Record (R i) (m i) (n i) =>
        elemCoef ω (b j).last t - elemCoef ω (b j).first t := fun i j t => by
      simp only [Block.elemCoef_sub]
      exact of_shape
    have h2 : Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i), (gate (δ i) ω t - 1) *
        ∑ j ∈ s, driftBound ζ lam (b j).chan.1 * |(b j).coef (recEval (g i) ω)| *
          (elemCoef ω (b j).last t - elemCoef ω (b j).first t) ^ 2) := by
      refine hδ.small.mono (C := M) (Eventually.of_forall fun i => ?_)
        (Eventually.of_forall fun i ω => ?_)
      · exact Fine.sum _ fun t _ => ((fine_gate (δ i) t measurable_id).sub (Fine.const 1)).mul
          (Fine.sum _ fun j _ => ((Fine.const _).mul (fc i j).abs).mul ((fe i j t).pow 2))
      rw [abs_of_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg
        (sub_nonneg.2 (gate_mem _ ω t).2) (sq_nonneg _) : 0 ≤ ∑ t ∈ Finset.range (n i),
          (1 - gate (δ i) ω t) * score ω t ^ 2), Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      have g0 := sub_nonneg.2 (gate_mem (δ i) ω t).2
      have hin : ∀ j ∈ s, 0 ≤ driftBound ζ lam (b j).chan.1 * |(b j).coef (recEval (g i) ω)| *
          (elemCoef ω (b j).last t - elemCoef ω (b j).first t) ^ 2 := fun j _ =>
        mul_nonneg (mul_nonneg (driftBound_nonneg hζ _ _) (abs_nonneg _)) (sq_nonneg _)
      rw [abs_mul, abs_sub_comm, abs_of_nonneg g0, abs_of_nonneg (Finset.sum_nonneg hin)]
      have : ∑ j ∈ s, driftBound ζ lam (b j).chan.1 * |(b j).coef (recEval (g i) ω)| *
          (elemCoef ω (b j).last t - elemCoef ω (b j).first t) ^ 2 ≤ M * score ω t ^ 2 := by
        rw [hM, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_left ((b j).coef_le _) (driftBound_nonneg hζ _ _))
          ?_ (sq_nonneg _) (mul_nonneg (driftBound_nonneg hζ _ _) (b j).bound_nonneg)
        rw [Block.elemCoef_sub, ← sq_abs, ← sq_abs (score ω t)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        split_ifs
        · exact abs_chanScore_le _ _ _
        · simp
      calc _ ≤ (1 - gate (δ i) ω t) * (M * score ω t ^ 2) := mul_le_mul_of_nonneg_left this g0
        _ = _ := by ring
    refine (h1.add h2).mono (C := 1) (Eventually.of_forall fZ) ?_
    filter_upwards [h.clock.eventually_gt_atTop 0] with i hi ω
    rw [one_mul]
    refine le_of_eq (congrArg _ ?_)
    -- the cost of a position is the sum of the costs of the blocks
    have hpos : ∀ t, driftCap ζ (m i) (n i) * |position s b (g i) (δ i) ω t| = gate (δ i) ω t *
        ∑ j ∈ s, driftBound ζ lam (b j).chan.1 * |(b j).coef (recEval (g i) ω)| *
          (elemCoef ω (b j).last t - elemCoef ω (b j).first t) ^ 2 := fun t => by
      have habs : |∑ j ∈ s, (b j).step (g i) ω t| = ∑ j ∈ s, |(b j).step (g i) ω t| := by
        by_cases hx : ∃ j ∈ s, (b j).step (g i) ω t ≠ 0
        · obtain ⟨j, hj, hne⟩ := hx
          have h0 : ∀ k ∈ s, k ≠ j → (b k).step (g i) ω t = 0 := fun k hk hkj =>
            (mul_eq_zero.1 (step_mul_step (g i) ((hprice j hj).trans (hprice k hk).symm)
              (hdis j hj k hk hkj.symm) ω t)).resolve_left hne
          rw [Finset.sum_eq_single_of_mem j hj h0,
            Finset.sum_eq_single_of_mem j hj fun k hk hkj => by rw [h0 k hk hkj, abs_zero]]
        · push Not at hx
          rw [Finset.sum_eq_zero hx, Finset.sum_eq_zero fun j hj => by rw [hx j hj, abs_zero],
            abs_zero]
      rw [position, abs_mul, abs_of_nonneg (gate_mem _ ω t).1, habs, mul_left_comm,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Block.step, abs_mul, Block.elemCoef_sub]
      split_ifs
      · rw [mul_left_comm, driftCap_mul_chanScore ht ζ _ hi]; ring
      · simp
    simp only [hpos, blockCost, sub_mul, one_mul, Finset.sum_sub_distrib, mul_sub]
    have hsw : ∑ t ∈ Finset.range (n i), ∑ j ∈ s, driftBound ζ lam (b j).chan.1 *
        |(b j).coef (recEval (g i) ω)| * (elemCoef ω (b j).last t - elemCoef ω (b j).first t) ^ 2 =
        ∑ j ∈ s, driftBound ζ lam (b j).chan.1 * |(b j).coef (recEval (g i) ω)| *
          ∑ t ∈ Finset.range (n i), (elemCoef ω (b j).last t - elemCoef ω (b j).first t) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [hsw]; ring

/-- The score is an integer divided by `√h`, and `|T| ≤ T²` for an integer `T`. So the cap times the
absolute score is at most `ζ` times the squared score. -/
theorem driftCap_mul_score_le {ζ : ℝ} (hζ : 0 ≤ ζ) {R : Set ℝ} {m n : ℕ} (ω : Record R m n) (t : ℕ) :
    driftCap ζ m n * |score ω t| ≤ ζ * score ω t ^ 2 := by
  rw [driftCap, score, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_mul_div_comm, div_pow,
    ← mul_div_assoc, ← pow_two]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hζ) (sq_nonneg _)
  have h : ∀ T : ℤ, |T| ≤ T ^ 2 := fun T => by
    rcases eq_or_ne T 0 with rfl | h0
    · simp
    · rw [← sq_abs]; nlinarith [Int.one_le_abs h0]
  exact_mod_cast h (wordSum (lineSign ω) m t)

/-- The magnitude laws allow trading with the actual magnitudes. Eventually the second moment is
positive, the allowed magnitudes are bounded, and at each magnitude the price factor is either the
standardized magnitude or zero. The gate with height `δ` removes little, and `X` bounds the
standardized magnitudes. The quantity in `small` tends to zero. For `ζ ≥ 0` and fixed blocks it
eventually bounds the absolute value of every single gain, up to a constant factor
(`abs_gain_le`). -/
structure Tradable (l : Filter ι) (m n : ι → ℕ) {R : ι → Set ℝ} (νs : ∀ i, Measure (R i))
    (g : ∀ i, Score → R i → ℝ) (ζ : ℝ) (δ X : ι → ℝ) : Prop where
  moment_pos : ∀ᶠ i in l, 0 < secondMoment (νs i)
  fine : ∀ᶠ i in l, Fine fun r : R i => (r : ℝ)
  trunc : ∀ᶠ i in l, ∀ r, g i .price r = (r : ℝ) / √(secondMoment (νs i)) ∨ g i .price r = 0
  gate : GateSmall l m n νs δ
  gate_nonneg : ∀ᶠ i in l, 0 ≤ δ i
  bound : ∀ᶠ i in l, 0 ≤ X i ∧ ∀ r : R i, |(r : ℝ)| / √(secondMoment (νs i)) ≤ X i
  small : Tendsto (fun i => δ i * (X i + driftCap ζ (m i) (n i) * (1 + X i ^ 2))) l (𝓝 0)

variable {ζ : ℝ} {δ X : ι → ℝ}

/-- The mean square of the difference between the standardized magnitude and the price factor tends
to zero. -/
theorem Tradable.tendsto_tail (h : MagRegime l m n νs lam ρ g c) (hT : Tradable l m n νs g ζ δ X) :
    Tendsto (fun i => avg (νs i) fun r : R i =>
      ((r : ℝ) / √(secondMoment (νs i)) - g i .price r) ^ 2) l (𝓝 0) := by
  have h1 := h.mean_mul .price .price
  simp only [ite_true] at h1
  have h2 := h1.const_sub 1
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [hT.moment_pos, hT.fine, hT.trunc] with i hv fr ht
  have fg := h.fine i .price
  have e : (fun r : R i => ((r : ℝ) / √(secondMoment (νs i)) - g i .price r) ^ 2) =
      fun r : R i => (secondMoment (νs i))⁻¹ * (r : ℝ) ^ 2 - g i .price r * g i .price r := by
    ext r
    have e1 : (secondMoment (νs i))⁻¹ * (r : ℝ) ^ 2 = ((r : ℝ) / √(secondMoment (νs i))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hv.le]; ring
    rw [e1]
    rcases ht r with a | a <;> rw [a] <;> ring
  rw [e, avg_sub _ ((Fine.const _).mul (fr.pow 2)) (fg.mul fg), avg_const_mul]
  congr 1
  exact (inv_mul_cancel₀ hv.ne').symm

/-- **The total gain on the record.** -/
theorem MagRegime.small_gain (h : MagRegime l m n νs lam ρ g c) (hT : Tradable l m n νs g ζ δ X)
    (hζ : 0 ≤ ζ) (hdis : BlocksDisjoint s b) (hprice : ∀ j ∈ s, (b j).kind = .price) :
    Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i),
        gain s b (g i) (secondMoment (νs i)) ζ (δ i) ω t) -
      (blockLin s b (recEval (g i) ω) - blockCost s b ζ (recEval (g i) ω)) := by
  have hc := h.toClockRegime
  have h1 := h.small_blockLin s b hT.gate
  have h2 := small_cost s b hc h.fine hζ hdis hprice hT.gate
  obtain ⟨Cc, hCc0, hCc⟩ := exists_blockCost_le s b hζ
  set K := blockBound s b with hK
  have hK0 : 0 ≤ K := blockBound_nonneg s b
  have hκ : ∀ i, 0 ≤ driftCap ζ (m i) (n i) := fun i => div_nonneg hζ (Real.sqrt_nonneg _)
  set P : ∀ i, Record (R i) (m i) (n i) → ℕ → ℝ := fun i ω t => position s b (g i) (δ i) ω t with hP
  set y : ∀ i, R i → ℝ := fun i r => (r : ℝ) / √(secondMoment (νs i)) - g i .price r with hy
  set u : ι → ℝ := fun i => avg (νs i) fun r => y i r ^ 2 with hu
  have hulim : Tendsto u l (𝓝 0) := hT.tendsto_tail h
  have hu0 : ∀ i, 0 ≤ u i := fun i => avg_nonneg _ fun r => sq_nonneg _
  set sq : ι → ℝ := fun i => avg (νs i) fun r => g i .price r ^ 2 with hsq
  have hslim : Tendsto sq l (𝓝 1) := by
    have := h.mean_mul .price .price
    simpa only [ite_true, ← pow_two] using this
  have fP : ∀ i t, Fine fun ω => P i ω t := fun i t => fine_position s b (h.fine i) (δ i) t
  have pP : ∀ i t, PastDep t fun ω => P i ω t := fun i t => pastDep_position s b (h.fine i) t
  have leP : ∀ i ω t, |P i ω t| ≤ K * |score ω t| := fun i ω t => abs_position_le s b ω t
  have leP2 : ∀ i ω t, P i ω t ^ 2 ≤ K ^ 2 * score ω t ^ 2 := fun i ω t => by
    rw [← sq_abs, ← sq_abs (score ω t), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (leP i ω t) 2
  have leC : ∀ i ω t, driftCap ζ (m i) (n i) * |P i ω t| ≤ ζ * K * score ω t ^ 2 := fun i ω t => by
    refine (mul_le_mul_of_nonneg_left (leP i ω t) (hκ i)).trans ?_
    calc _ = K * (driftCap ζ (m i) (n i) * |score ω t|) := by ring
      _ ≤ K * (ζ * score ω t ^ 2) := mul_le_mul_of_nonneg_left (driftCap_mul_score_le hζ ω t) hK0
      _ = _ := by ring
  have fs : ∀ i t, Fine fun ω : Record (R i) (m i) (n i) => score ω t ^ 2 := fun i t =>
    (fine_score t measurable_id).pow 2
  -- sums of integrals that are at most a multiple of the squared scores
  have hsum : ∀ᶠ i in l, ∀ (a : ℝ) (F : ℕ → Record (R i) (m i) (n i) → ℝ), 0 ≤ a →
      (∀ t, Fine (F t)) → (∀ t ω, F t ω ≤ a * score ω t ^ 2) →
      ∑ t ∈ Finset.range (n i), ∫ ω, F t ω ∂fairLaw (m i) (n i) (νs i) ≤ a * 2 := by
    filter_upwards [eventually_sum_sq_le hc νs] with i hi a F ha fF hF
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi ha)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← integral_const_mul]
    exact integral_mono ((fF t).integrable _) (((Fine.const a).mul (fs i t)).integrable _) (hF t)
  -- the part of the gain at the magnitudes where the price factor is zero
  set B1 : ∀ i, ℕ → Record (R i) (m i) (n i) → R i → ℝ := fun i t ω r => P i ω t * y i r with hB1
  have fy : ∀ᶠ i in l, Fine (y i) := hT.fine.mono fun i fr => (fr.div_const _).sub (h.fine i _)
  have pred : ∀ i (F : ℝ → ℝ), (∀ t, Fine fun ω => F (P i ω t)) → ∀ (k : R i → ℝ), Fine k →
      Predictable (m := m i) (n := n i) fun t ω r => F (P i ω t) * k r := fun i F fF k fk =>
    ⟨fun t r => (pP i t).comp fun x => F x * k r, fun t =>
      ((fF t).app measurable_fst).mul (fk.app measurable_snd)⟩
  have e1 : Small l m n νs fun i ω => ∑ t ∈ Finset.range (n i), inc (B1 i) t ω := by
    have hp : ∀ᶠ i in l, Predictable (B1 i) := fy.mono fun i fk => pred i (fun x => x) (fP i) _ fk
    refine Small.of_sq (hp.mono fun i hp => hp.fine_sum_inc _)
      (squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun ω => sq_nonneg _)
        (g := fun i => K ^ 2 * u i * 2) ?_ (by simpa using (hulim.const_mul (K ^ 2)).mul_const 2))
    filter_upwards [hp, hsum] with i hp hs
    rw [integral_sum_inc_sq (νs i) hp le_rfl]
    have e : ∀ t ω, (avg (νs i) fun r => B1 i t ω r ^ 2) = P i ω t ^ 2 * u i := fun t ω => by
      simp only [hB1, mul_pow]; exact avg_const_mul _ _ _
    simp only [e]
    refine hs _ _ (mul_nonneg (sq_nonneg _) (hu0 i)) (fun t => ((fP i t).pow 2).mul (Fine.const _))
      fun t ω => ?_
    calc _ ≤ K ^ 2 * score ω t ^ 2 * u i := mul_le_mul_of_nonneg_right (leP2 i ω t) (hu0 i)
      _ = _ := by ring
  -- the centred squares of the price changes below the cutoff
  have fr : ∀ i t, Fine fun ω => √(driftCap ζ (m i) (n i) * |P i ω t|) := fun i t =>
    ((Fine.const _).mul (fP i t).abs).sqrt
  set Q : ∀ i, ℕ → Record (R i) (m i) (n i) → R i → ℝ := fun i t ω r =>
    √(driftCap ζ (m i) (n i) * |P i ω t|) * g i .price r with hQ
  have hQp : ∀ i, Predictable (Q i) := fun i =>
    pred i (fun x => √(driftCap ζ (m i) (n i) * |x|)) (fr i) _ (h.fine i _)
  have hsqr : ∀ i ω t, √(driftCap ζ (m i) (n i) * |P i ω t|) ^ 2 =
      driftCap ζ (m i) (n i) * |P i ω t| := fun i ω t =>
    Real.sq_sqrt (mul_nonneg (hκ i) (abs_nonneg _))
  have hQ2 : ∀ i t ω r, Q i t ω r ^ 2 =
      driftCap ζ (m i) (n i) * |P i ω t| * g i .price r ^ 2 := fun i t ω r => by
    simp only [hQ]; rw [mul_pow, hsqr]
  obtain ⟨C, hC1, hC⟩ := h.cut
  have e2 : Small l m n νs fun i ω => ∑ t ∈ Finset.range (n i),
      (inc (Q i) t ω ^ 2 - avg (νs i) fun r => Q i t ω r ^ 2) := by
    have lim : Tendsto (fun i => ζ ^ 2 * K ^ 2 * C ^ 2 * 4 * (√(pairClock (m i) (n i)))⁻¹) l
        (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp hc.clock)).const_mul (ζ ^ 2 * K ^ 2 * C ^ 2 * 4)
    refine Small.of_sq (Eventually.of_forall fun i => Fine.sum _ fun t _ => ?_)
      (squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun ω => sq_nonneg _) ?_ lim)
    · refine ((hQp i).fine_inc t measurable_id |>.pow 2).sub ?_
      simp only [hQ2]
      have e : ∀ ω, (avg (νs i) fun r => driftCap ζ (m i) (n i) * |P i ω t| * g i .price r ^ 2) =
          driftCap ζ (m i) (n i) * |P i ω t| * sq i := fun ω => avg_const_mul _ _ _
      simp only [e]
      exact ((Fine.const _).mul (fP i t).abs).mul (Fine.const _)
    filter_upwards [hsum, hC, hslim.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
      hc.clock.eventually_gt_atTop 0] with i hs hCi hsi hh
    obtain ⟨hc1, hc4, hgc⟩ := hCi
    refine (integral_even_sub_sq (νs i) (hQp i) le_rfl).trans ?_
    have e : ∀ t ω, (avg (νs i) fun r => Q i t ω r ^ 4) = driftCap ζ (m i) (n i) ^ 2 *
        P i ω t ^ 2 * avg (νs i) fun r => g i .price r ^ 4 := fun t ω => by
      rw [← avg_const_mul]
      congr 1; ext r
      rw [show Q i t ω r ^ 4 = (Q i t ω r ^ 2) ^ 2 by ring, hQ2, mul_pow, mul_pow, sq_abs]; ring
    have h4 : (avg (νs i) fun r => g i .price r ^ 4) ≤ C ^ 2 * c i ^ 2 * 2 := by
      refine (avg_mono (νs i) ((h.fine i _).pow 4) ((Fine.const (C ^ 2 * c i ^ 2)).mul
        ((h.fine i .price).pow 2)) fun r => ?_).trans ?_
      · have := pow_le_pow_left₀ (abs_nonneg _) (hgc .price r) 2
        rw [sq_abs, mul_pow] at this
        calc g i .price r ^ 4 = g i .price r ^ 2 * g i .price r ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      · rw [avg_const_mul]
        exact mul_le_mul_of_nonneg_left hsi.le (by positivity)
    have h40 : 0 ≤ avg (νs i) fun r => g i .price r ^ 4 := avg_nonneg _ fun r => by positivity
    simp only [e]
    refine (hs (driftCap ζ (m i) (n i) ^ 2 * K ^ 2 * avg (νs i) fun r => g i .price r ^ 4) _
      (by positivity) (fun t => ((Fine.const _).mul ((fP i t).pow 2)).mul (Fine.const _))
      fun t ω => ?_).trans ?_
    · calc _ ≤ driftCap ζ (m i) (n i) ^ 2 * (K ^ 2 * score ω t ^ 2) *
            avg (νs i) fun r => g i .price r ^ 4 := by
            gcongr; exact leP2 i ω t
        _ = _ := by ring
    · have hq : 0 < √(pairClock (m i) (n i)) := Real.sqrt_pos.2 hh
      have h5 : driftCap ζ (m i) (n i) ^ 2 * c i ^ 2 ≤ ζ ^ 2 * (√(pairClock (m i) (n i)))⁻¹ := by
        have h6 : c i ^ 2 ≤ √(pairClock (m i) (n i)) :=
          (pow_le_pow_right₀ hc1 (by norm_num)).trans hc4
        calc _ ≤ driftCap ζ (m i) (n i) ^ 2 * √(pairClock (m i) (n i)) := by gcongr
          _ = _ := by rw [driftCap]; field_simp
      calc _ ≤ driftCap ζ (m i) (n i) ^ 2 * K ^ 2 * (C ^ 2 * c i ^ 2 * 2) * 2 := by gcongr
        _ = K ^ 2 * C ^ 2 * 4 * (driftCap ζ (m i) (n i) ^ 2 * c i ^ 2) := by ring
        _ ≤ K ^ 2 * C ^ 2 * 4 * (ζ ^ 2 * (√(pairClock (m i) (n i)))⁻¹) := by gcongr
        _ = _ := by ring
  -- the squares of the price changes at the magnitudes where the price factor is zero
  set B3 : ∀ i, ℕ → Record (R i) (m i) (n i) → R i → ℝ := fun i t ω r =>
    √(driftCap ζ (m i) (n i) * |P i ω t|) * y i r with hB3
  have hB32 : ∀ i t ω r, B3 i t ω r ^ 2 =
      driftCap ζ (m i) (n i) * |P i ω t| * y i r ^ 2 := fun i t ω r => by
    simp only [hB3]; rw [mul_pow, hsqr]
  have e3 : Small l m n νs fun i ω => ∑ t ∈ Finset.range (n i), inc (B3 i) t ω ^ 2 := by
    have hp : ∀ᶠ i in l, Predictable (B3 i) := fy.mono fun i fk =>
      pred i (fun x => √(driftCap ζ (m i) (n i) * |x|)) (fr i) _ fk
    refine Small.of_nonneg (hp.mono fun i hp => Fine.sum _ fun t _ =>
      (hp.fine_inc t measurable_id).pow 2) (Eventually.of_forall fun i ω =>
        Finset.sum_nonneg fun t _ => sq_nonneg _) (squeeze_zero' (Eventually.of_forall fun i =>
          integral_nonneg fun ω => Finset.sum_nonneg fun t _ => sq_nonneg _)
        (g := fun i => ζ * K * u i * 2) ?_ (by simpa using (hulim.const_mul (ζ * K)).mul_const 2))
    filter_upwards [hp, hsum] with i hp hs
    have f3 : ∀ t, Fine fun ω : Record (R i) (m i) (n i) => inc (B3 i) t ω ^ 2 := fun t =>
      (hp.fine_inc t measurable_id).pow 2
    rw [integral_finsetSum _ fun t _ => (f3 t).integrable _]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t ht => ?_))
      (hs (ζ * K * u i) (fun t ω => driftCap ζ (m i) (n i) * |P i ω t| * u i)
        (mul_nonneg (mul_nonneg hζ hK0) (hu0 i))
        (fun t => ((Fine.const _).mul (fP i t).abs).mul (Fine.const _)) fun t ω => ?_)
    · have := integral_inc_even (νs i) hp (Finset.mem_range.1 ht) (PastDep.const 1) (Fine.const 1)
        (F := fun x => x ^ 2) (by fun_prop) (fun x => by ring)
      simp only [one_mul] at this
      refine this.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
      simp only [hB32]; exact avg_const_mul _ _ _
    · calc _ ≤ ζ * K * score ω t ^ 2 * u i := mul_le_mul_of_nonneg_right (leC i ω t) (hu0 i)
        _ = _ := by ring
  -- the uncentred part of the cost
  have hlim : Tendsto (fun i => (1 + sq i) / 2) l (𝓝 1) := by
    simpa using (hslim.const_add 1).div_const 2
  have h4 : Small l m n νs fun i ω => (1 + sq i) / 2 *
      ((∑ t ∈ Finset.range (n i), driftCap ζ (m i) (n i) * |P i ω t|) -
        blockCost s b ζ (recEval (g i) ω)) := by
    refine h2.bdd_mul (Eventually.of_forall fun i => Fine.const _) (C := 2) ?_
    filter_upwards [hlim.abs.eventually_lt_const (by norm_num : |(1 : ℝ)| < 2)] with i hi ω
      using hi.le
  have h5 : Small l m n νs fun i ω => blockCost s b ζ (recEval (g i) ω) * ((1 + sq i) / 2 - 1) := by
    refine (Small.of_tendsto ?_).bdd_mul (Eventually.of_forall fun i =>
      (isCyl_blockCost s b ζ).fine (h.fine i) measurable_id) (C := Cc)
      (Eventually.of_forall fun i ω => hCc _)
    simpa using hlim.sub_const 1
  refine ((((h1.add e1).sub (e2.const_mul (1 / 2))).sub (e3.const_mul (1 / 2))).sub
    (h4.add h5)).congr' ?_
  filter_upwards [hT.moment_pos, hT.trunc] with i hv ht ω
  have key : ∑ t ∈ Finset.range (n i), gain s b (g i) (secondMoment (νs i)) ζ (δ i) ω t =
      (∑ t ∈ Finset.range (n i), inc (gatedInc s b (g i) (δ i)) t ω) +
      (∑ t ∈ Finset.range (n i), inc (B1 i) t ω) -
      1 / 2 * (∑ t ∈ Finset.range (n i), (inc (Q i) t ω ^ 2 - avg (νs i) fun r => Q i t ω r ^ 2)) -
      1 / 2 * (∑ t ∈ Finset.range (n i), inc (B3 i) t ω ^ 2) -
      (1 + sq i) / 2 * ∑ t ∈ Finset.range (n i), driftCap ζ (m i) (n i) * |P i ω t| := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht' => ?_
    have htn := Finset.mem_range.1 ht'
    set r := (ω.2 ⟨t, htn⟩).2 with hr
    set σ : ℝ := (((ω.2 ⟨t, htn⟩).1 : ℤ) : ℝ) with hσ
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, abs_sign, one_pow]
    set x : ℝ := (r : ℝ) / √(secondMoment (νs i)) with hx
    have a0 : priceChange ⟨t, htn⟩ ω / √(secondMoment (νs i)) = σ * x := by
      rw [hx, ← mul_div_assoc]; rfl
    have a0' : priceChange ⟨t, htn⟩ ω ^ 2 / secondMoment (νs i) = x ^ 2 := by
      have : priceChange ⟨t, htn⟩ ω ^ 2 / secondMoment (νs i) =
          (priceChange ⟨t, htn⟩ ω / √(secondMoment (νs i))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hv.le]
      rw [this, a0, mul_pow, hσ2, one_mul]
    have a1 : inc (gatedInc s b (g i) (δ i)) t ω = P i ω t * (σ * g i .price r) := by
      simp only [inc, htn, dite_true, gatedInc, blockInc, hP, position]
      have : ∑ j ∈ s, (b j).step (g i) ω t * g i (b j).kind r =
          (∑ j ∈ s, (b j).step (g i) ω t) * g i .price r := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j hj => by rw [hprice j hj]
      rw [this]; ring
    have a2 : inc (B1 i) t ω = σ * (P i ω t * (x - g i .price r)) := by
      simp only [inc, htn, dite_true, hB1, hy]; rfl
    have a3 : inc (Q i) t ω ^ 2 = driftCap ζ (m i) (n i) * |P i ω t| * g i .price r ^ 2 := by
      simp only [inc, htn, dite_true]
      rw [mul_pow, hQ2, hσ2, one_mul]
    have a4 : inc (B3 i) t ω ^ 2 =
        driftCap ζ (m i) (n i) * |P i ω t| * (x - g i .price r) ^ 2 := by
      simp only [inc, htn, dite_true]
      rw [mul_pow, hB32, hσ2, one_mul]
    have a5 : (avg (νs i) fun r => Q i t ω r ^ 2) =
        driftCap ζ (m i) (n i) * |P i ω t| * sq i := by
      simp only [hQ2]; exact avg_const_mul _ _ _
    have a6 : x ^ 2 = g i .price r ^ 2 + (x - g i .price r) ^ 2 := by
      rcases ht r with a | a <;> rw [a] <;> ring
    rw [a1, a2, a3, a4, a5, gain, dite_eq_left htn, a0, a0', a6]
    simp only [hP]
    ring
  rw [key]; ring

end ConditionalDriftTestPower
