/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Joint
public import ConditionalDriftTestPower.ClockBasics
public import ConditionalDriftTestPower.Densities

/-!
# Simple fields on the record
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {R : Set ℝ} {lam : ℝ≥0∞}

/-- One block of a simple field: on `(lo, hi]` its value for the scores of kind `kind` in channel
`chan` is a bounded continuous function of finitely many path values at times up to `lo`. -/
structure Block (lam : ℝ≥0∞) where
  /-- The kind of the scores. -/
  kind : Score
  /-- The channel. -/
  chan : Channel lam
  /-- The left end of the time interval. -/
  lo : Set.Icc (0 : ℝ) 1
  /-- The right end of the time interval. -/
  hi : Set.Icc (0 : ℝ) 1
  le : lo ≤ hi
  /-- The value on the interval. -/
  coef : (Elem lam → ℝ) → ℝ
  cyl : IsCyl coef
  past : ∃ F : Finset (Elem lam), (∀ e ∈ F, ∃ a j x, e = some (a, j, x) ∧ x ≤ lo) ∧
    DependsOn coef (F : Set (Elem lam))
  /-- A bound of the value. -/
  bound : ℝ
  coef_le : ∀ x, |coef x| ≤ bound

namespace Block

/-- The statistic at the right end. -/
def last (b : Block lam) : Elem lam := some (b.kind, b.chan, b.hi)

/-- The statistic at the left end. -/
def first (b : Block lam) : Elem lam := some (b.kind, b.chan, b.lo)

/-- The increment of the clock over the block. -/
noncomputable def mass (b : Block lam) : ℝ := (clock lam b.chan.1 b.hi : ℝ) - clock lam b.chan.1 b.lo

theorem bound_nonneg (b : Block lam) : 0 ≤ b.bound := (abs_nonneg _).trans (b.coef_le 0)

/-- The coefficient of the scores at step `t` of the record. -/
noncomputable def step {m n : ℕ} (b : Block lam) (g : Score → R → ℝ) (ω : Record R m n) (t : ℕ) :
    ℝ :=
  b.coef (recEval g ω) * (elemCoef ω b.last t - elemCoef ω b.first t)

theorem elemCoef_sub {m n : ℕ} (b : Block lam) (ω : Record R m n) (t : ℕ) :
    elemCoef ω b.last t - elemCoef ω b.first t =
      if ⌊(n : ℝ) * b.lo.1⌋₊ ≤ t ∧ t < ⌊(n : ℝ) * b.hi.1⌋₊ then chanScore lam b.chan.1 ω t else 0 := by
  have h : ⌊(n : ℝ) * b.lo.1⌋₊ ≤ ⌊(n : ℝ) * b.hi.1⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left b.le n.cast_nonneg)
  simp only [last, first, elemCoef]
  by_cases h1 : t < ⌊(n : ℝ) * b.hi.1⌋₊ <;> by_cases h2 : t < ⌊(n : ℝ) * b.lo.1⌋₊
  · simp [h1, h2]
  · simp [h1, h2, not_lt.1 h2]
  · exact absurd (h2.trans_le h) h1
  · simp [h1, h2]

theorem pastDep_recEval {m n : ℕ} {g : Score → R → ℝ} (hg : ∀ a, Fine (g a)) {a : Score} {j : Channel lam}
    {x : Set.Icc (0 : ℝ) 1} {t : ℕ} (h : ⌊(n : ℝ) * x.1⌋₊ ≤ t) :
    PastDep t fun ω : Record R m n => recEval g ω (some (a, j, x)) := by
  refine PastDep.sum fun s _ => ?_
  by_cases hs : s < ⌊(n : ℝ) * x.1⌋₊
  · exact (predictable_elem hg _).inc (hs.trans_le h)
  · have : (inc (fun t (ω : Record R m n) r => elemCoef ω (some (a, j, x)) t *
        elemMag g (some (a, j, x)) r) s) = fun _ => 0 := by
      ext ω; simp [inc, elemCoef, hs]
    rw [this]; exact PastDep.const 0

theorem pastDep_step {m n : ℕ} (b : Block lam) {g : Score → R → ℝ} (hg : ∀ a, Fine (g a)) (t : ℕ) :
    PastDep t fun ω : Record R m n => b.step g ω t := by
  simp only [step, elemCoef_sub]
  by_cases h : ⌊(n : ℝ) * b.lo.1⌋₊ ≤ t ∧ t < ⌊(n : ℝ) * b.hi.1⌋₊
  · simp only [h, and_self, ite_true]
    obtain ⟨F, hF, hd⟩ := b.past
    refine PastDep.comp₂ (f := fun ω => b.coef (recEval g ω)) (fun ω ω' h1 h2 => hd fun e he => ?_)
      (pastDep_chanScore lam _ t) fun x y => x * y
    obtain ⟨a, j, x, rfl, hx⟩ := hF e he
    have hx' : x.1 ≤ b.lo.1 := hx
    exact pastDep_recEval hg ((Nat.floor_le_floor
      (mul_le_mul_of_nonneg_left hx' n.cast_nonneg)).trans h.1) ω ω' h1 h2
  · simp only [h, ite_false, mul_zero]; exact PastDep.const 0

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_step' {m n : ℕ} (b : Block lam) {g : Score → R → ℝ} (hg : ∀ a, Fine (g a)) (t : ℕ)
    {A : Type*} [MeasurableSpace A] {k : A → Record R m n} (hk : Measurable k) :
    Fine fun a => b.step g (k a) t :=
  (b.cyl.fine hg hk).mul ((fine_elemCoef _ t hk).sub (fine_elemCoef _ t hk))

theorem abs_step_le {m n : ℕ} (b : Block lam) (g : Score → R → ℝ) (ω : Record R m n) (t : ℕ) :
    |b.step g ω t| ≤ b.bound * |score ω t| := by
  rw [step, abs_mul, elemCoef_sub]
  refine mul_le_mul (b.coef_le _) ?_ (abs_nonneg _) b.bound_nonneg
  split_ifs
  · exact abs_chanScore_le _ _ _
  · simp

end Block

/-- The gate: scores above the height `δ` are left out. -/
noncomputable def gate {m n : ℕ} (δ : ℝ) (ω : Record R m n) (t : ℕ) : ℝ :=
  if |score ω t| ≤ δ then 1 else 0

theorem pastDep_gate {m n : ℕ} (δ : ℝ) (t : ℕ) :
    PastDep t fun ω : Record R m n => gate δ ω t :=
  (pastDep_score t).comp fun x => if |x| ≤ δ then 1 else 0

theorem gate_mem {m n : ℕ} (δ : ℝ) (ω : Record R m n) (t : ℕ) :
    0 ≤ gate δ ω t ∧ gate δ ω t ≤ 1 := by
  unfold gate; split_ifs <;> simp

@[aesop safe apply (transparency! := reducible) (rule_sets := [Measurable])]
theorem fine_gate {m n : ℕ} (δ : ℝ) (t : ℕ) {A : Type*} [MeasurableSpace A]
    {k : A → Record R m n} (hk : Measurable k) : Fine fun a => gate δ (k a) t := by
  unfold gate
  exact Fine.ite_le (fine_score t hk).abs (Fine.const δ) (Fine.const 1) (Fine.const 0)

variable {J : Type*} (s : Finset J) (b : J → Block lam)

/-- The increment of a finite family of blocks at step `t`. -/
noncomputable def blockInc {m n : ℕ} (g : Score → R → ℝ) (t : ℕ) (ω : Record R m n) (r : R) : ℝ :=
  ∑ j ∈ s, (b j).step g ω t * g (b j).kind r

/-- The increment of a finite family of blocks at step `t`, passed through the gate. -/
noncomputable def gatedInc {m n : ℕ} (g : Score → R → ℝ) (δ : ℝ) (t : ℕ)
    (ω : Record R m n) (r : R) : ℝ :=
  gate δ ω t * blockInc s b g t ω r

/-- The integral of a finite family of blocks, as a function of the statistics. -/
noncomputable def blockLin (x : Elem lam → ℝ) : ℝ :=
  ∑ j ∈ s, (b j).coef x * (x (b j).last - x (b j).first)

/-- The energy of a finite family of blocks. -/
noncomputable def blockEn (x : Elem lam → ℝ) : ℝ := ∑ j ∈ s, (b j).coef x ^ 2 * (b j).mass

/-- The sum of the bounds of a family of blocks. -/
noncomputable def blockBound : ℝ := ∑ j ∈ s, (b j).bound

theorem blockBound_nonneg : 0 ≤ blockBound s b := Finset.sum_nonneg fun j _ => (b j).bound_nonneg

theorem predictable_blockInc {m n : ℕ} {g : Score → R → ℝ} (hg : ∀ a, Fine (g a)) :
    Predictable (m := m) (n := n) (blockInc s b g) :=
  ⟨fun t r => PastDep.sum fun j _ => ((b j).pastDep_step hg t).comp fun x => x * g (b j).kind r,
    fun t => by
      unfold blockInc
      exact Fine.sum _ fun j _ => ((b j).fine_step' hg t measurable_fst).mul
        ((hg _).app measurable_snd)⟩

theorem predictable_gatedInc {m n : ℕ} {g : Score → R → ℝ} (hg : ∀ a, Fine (g a)) (δ : ℝ) :
    Predictable (m := m) (n := n) (gatedInc s b g δ) :=
  ⟨fun t r => (pastDep_gate δ t).comp₂ ((predictable_blockInc s b hg).past t r) fun x y => x * y,
    fun t => (fine_gate δ t measurable_fst).mul ((predictable_blockInc s b hg).fine t)⟩

theorem abs_blockInc_le {m n : ℕ} {g : Score → R → ℝ} {C : ℝ} {r : R} (hC : ∀ a, |g a r| ≤ C)
    (t : ℕ) (ω : Record R m n) : |blockInc s b g t ω r| ≤ blockBound s b * C * |score ω t| := by
  unfold blockInc blockBound
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  calc _ ≤ ((b j).bound * |score ω t|) * C := mul_le_mul ((b j).abs_step_le g ω t) (hC _)
        (abs_nonneg _) (mul_nonneg (b j).bound_nonneg (abs_nonneg _))
    _ = _ := by ring

theorem abs_gatedInc_le {m n : ℕ} {g : Score → R → ℝ} {C : ℝ} {r : R} (hC : ∀ a, |g a r| ≤ C)
    (δ : ℝ) (t : ℕ) (ω : Record R m n) :
    |gatedInc s b g δ t ω r| ≤ blockBound s b * C * |score ω t| := by
  rw [gatedInc, abs_mul, abs_of_nonneg (gate_mem δ ω t).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gate_mem δ ω t).2).trans
    (abs_blockInc_le s b hC t ω)

theorem abs_gatedInc_le' {m n : ℕ} {g : Score → R → ℝ} {C δ : ℝ} (hδ : 0 ≤ δ) (hC0 : 0 ≤ C) {r : R}
    (hC : ∀ a, |g a r| ≤ C) (t : ℕ) (ω : Record R m n) :
    |gatedInc s b g δ t ω r| ≤ blockBound s b * C * δ := by
  have h0 := mul_nonneg (blockBound_nonneg s b) hC0
  by_cases h : |score ω t| ≤ δ
  · exact (abs_gatedInc_le s b hC δ t ω).trans (mul_le_mul_of_nonneg_left h h0)
  · rw [gatedInc, gate, ite_eq_right h, zero_mul, abs_zero]; positivity

/-- The squared increment in terms of the score and the magnitude factors. -/
theorem sq_blockInc_le {m n : ℕ} (g : Score → R → ℝ) (t : ℕ) (ω : Record R m n) (r : R) :
    blockInc s b g t ω r ^ 2 ≤
      blockBound s b ^ 2 * score ω t ^ 2 * (g .price r * g .price r + g .orth r * g .orth r) := by
  set M := max |g .price r| |g .orth r| with hM
  have h1 := abs_blockInc_le s b (C := M) (g := g) (r := r)
    (fun a => by cases a <;> simp [hM]) t ω
  have h2 : M ^ 2 ≤ g .price r * g .price r + g .orth r * g .orth r := by
    rw [hM]
    rcases max_choice |g .price r| |g .orth r| with h | h <;> rw [h, sq_abs] <;>
      nlinarith [sq_nonneg (g .price r), sq_nonneg (g .orth r)]
  calc _ = |blockInc s b g t ω r| ^ 2 := (sq_abs _).symm
    _ ≤ (blockBound s b * M * |score ω t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = blockBound s b ^ 2 * score ω t ^ 2 * M ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
    _ ≤ _ := by gcongr

theorem isCyl_blockLin : IsCyl (blockLin s b) :=
  IsCyl.sum s fun j _ => (b j).cyl.mul ((IsCyl.coord _).sub (IsCyl.coord _))

theorem isCyl_blockEn : IsCyl (blockEn s b) :=
  IsCyl.sum s fun j _ => (b j).cyl.comp (f := fun x => x ^ 2 * (b j).mass) (by fun_prop)

/-- The sum of the increments is the integral of the blocks. -/
theorem sum_inc_blockInc {R : Set ℝ} {m n : ℕ} (g : Score → R → ℝ) (ω : Record R m n) :
    ∑ t ∈ Finset.range n, inc (blockInc s b g) t ω = blockLin s b (recEval g ω) := by
  have h : ∀ e : J → Elem lam, ∑ j ∈ s, (b j).coef (recEval g ω) * recEval g ω (e j) =
      ∑ t ∈ Finset.range n, ∑ j ∈ s, (b j).coef (recEval g ω) *
        inc (fun t ω r => elemCoef ω (e j) t * elemMag g (e j) r) t ω := fun e => by
    simp only [recEval, Finset.mul_sum]; exact Finset.sum_comm
  simp only [blockLin, mul_sub, Finset.sum_sub_distrib]
  rw [h, h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_sub_distrib]
  unfold inc
  split_ifs with ht
  · rw [blockInc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Block.step, Block.last, Block.first, elemMag]; ring
  · simp

/-- Distinct blocks of the family differ in kind or channel, or their time intervals do not
overlap. -/
def BlocksDisjoint : Prop := ∀ j ∈ s, ∀ k ∈ s, j ≠ k → (b j).kind ≠ (b k).kind ∨
  (b j).chan ≠ (b k).chan ∨ (b j).hi ≤ (b k).lo ∨ (b k).hi ≤ (b j).lo

theorem elemField_sub (ρ : ℝ) (b : Block lam) (z : Score × Channel lam × ℝ) :
    elemField ρ b.last z - elemField ρ b.first z =
      Set.indicator (Wiener.box b.kind b.chan (Set.Ioc b.lo.1 b.hi.1)) (fun _ => 1) z := by
  have h0 := b.lo.2.1
  have h1 : b.lo.1 ≤ b.hi.1 := b.le
  simp only [elemField, Block.last, Block.first, Set.indicator_apply, Wiener.box,
    Set.mem_ofPred_eq, Set.mem_Ioc]
  by_cases hk : z.1 = b.kind <;> by_cases hc : z.2.1 = b.chan <;> simp only [hk, hc, true_and,
    false_and, ite_false, sub_self]
  by_cases h2 : z.2.2 ≤ b.lo.1
  · simp [h2, h2.trans h1, not_lt.2 h2]
  · have h3 := not_le.1 h2
    simp [h2, h3, h0.trans_lt h3]

/-- The energy of disjoint blocks. -/
theorem integral_block_sq (ρ : ℝ) (hdis : BlocksDisjoint s b) (c : J → ℝ) :
    ∫ z, (∑ j ∈ s, c j * (elemField ρ (b j).last z - elemField ρ (b j).first z)) ^ 2
      ∂chanMeasure lam = ∑ j ∈ s, c j ^ 2 * (b j).mass := by
  have := Wiener.isFiniteMeasure_chan lam
  have pt : ∀ z, (∑ j ∈ s, c j * (elemField ρ (b j).last z - elemField ρ (b j).first z)) ^ 2 =
      ∑ j ∈ s, Set.indicator (Wiener.box (b j).kind (b j).chan (Set.Ioc (b j).lo.1 (b j).hi.1))
        (fun _ => c j ^ 2) z := fun z => by
    simp only [elemField_sub]
    by_cases h : ∃ j ∈ s, z ∈ Wiener.box (b j).kind (b j).chan (Set.Ioc (b j).lo.1 (b j).hi.1)
    · obtain ⟨j, hj, hz⟩ := h
      have ho : ∀ k ∈ s, k ≠ j →
          z ∉ Wiener.box (b k).kind (b k).chan (Set.Ioc (b k).lo.1 (b k).hi.1) := by
        intro k hk hkj hz'
        rcases hdis j hj k hk hkj.symm with h | h | h | h
        · exact h (hz.1.symm.trans hz'.1)
        · exact h (hz.2.1.symm.trans hz'.2.1)
        · exact absurd (hz.2.2.2.trans h) (not_le.2 hz'.2.2.1)
        · exact absurd (hz'.2.2.2.trans h) (not_le.2 hz.2.2.1)
      rw [Finset.sum_eq_single_of_mem j hj fun k hk hkj => by simp [ho k hk hkj],
        Finset.sum_eq_single_of_mem j hj fun k hk hkj => by simp [ho k hk hkj]]
      simp [hz]
    · push Not at h
      rw [Finset.sum_eq_zero fun j hj => by simp [h j hj],
        Finset.sum_eq_zero fun j hj => by simp [h j hj]]
      simp
  simp only [pt]
  rw [integral_finsetSum _ fun j _ => (integrable_const _).indicator
    (Wiener.measurableSet_box _ _ measurableSet_Ioc)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : 0 ≤ (clock lam (b j).chan.1 (b j).hi : ℝ) - clock lam (b j).chan.1 (b j).lo := sub_nonneg.2
    (by exact_mod_cast clock_mono lam (b j).chan.1 (b j).lo.2.1 (b j).le (b j).hi.2.2)
  rw [integral_indicator_const _ (Wiener.measurableSet_box _ _ measurableSet_Ioc),
    measureReal_def, Wiener.chanMeasure_box _ _ (b j).lo.2.1 (b j).le (b j).hi.2.2,
    ENNReal.toReal_ofReal hm, smul_eq_mul, mul_comm]
  rfl

/-! ### The integrals and the energies of blocks on the record -/

variable {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {R : ι → Set ℝ} {νs : ∀ i, Measure (R i)}
  [∀ i, IsProbabilityMeasure (νs i)] {ρ : ℝ} {g : ∀ i, Score → R i → ℝ} {c : ι → ℝ}

/-- The scores that the gate at height `δ_i` removes are negligible in mean square. -/
def GateSmall (l : Filter ι) (m n : ι → ℕ) {R : ι → Set ℝ} (νs : ∀ i, Measure (R i)) (δ : ι → ℝ) :
    Prop :=
  Tendsto (fun i => ∑ t ∈ Finset.range (n i),
    ∫ ω, (1 - gate (δ i) ω t) * score ω t ^ 2 ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0)

theorem GateSmall.of_fourth {δ : ι → ℝ} (h0 : ∀ᶠ i in l, 0 < δ i)
    (h : Tendsto (fun i => (δ i ^ 2)⁻¹ * ∑ t ∈ Finset.range (n i),
      ∫ ω, score ω t ^ 4 ∂fairLaw (m i) (n i) (νs i)) l (𝓝 0)) : GateSmall l m n νs δ := by
  refine squeeze_zero' (Eventually.of_forall fun i => Finset.sum_nonneg fun t _ =>
    integral_nonneg fun ω => mul_nonneg (sub_nonneg.2 (gate_mem _ ω t).2) (sq_nonneg _)) ?_ h
  filter_upwards [h0] with i hi
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) (sum_large_le (νs i) hi)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show (1 - gate (δ i) ω t) * score ω t ^ 2 = ite _ _ _
  unfold gate
  split_ifs <;> simp

/-- The gate at height `δ / c_i` removes little. -/
theorem MagRegime.gateSmall (h : MagRegime l m n νs lam ρ g c) {δ : ℝ} (hδ : 0 < δ) :
    GateSmall l m n νs fun i => δ / c i := by
  obtain ⟨C, -, hC⟩ := h.cut
  refine GateSmall.of_fourth (hC.mono fun i hi => div_pos hδ (by linarith [hi.1])) ?_
  refine squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun t _ => integral_nonneg fun ω => by positivity)) ?_
    (by simpa using h.tendsto_fourth_cut.const_mul (δ ^ 2)⁻¹)
  filter_upwards [hC] with i hi
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun t _ => integral_nonneg fun ω => by
    positivity)
  rw [div_pow, inv_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi.1 (by norm_num)) (by positivity)

theorem MagRegime.eventually_second (h : MagRegime l m n νs lam ρ g c) :
    ∀ᶠ i in l, (avg (νs i) fun r => g i .price r * g i .price r + g i .orth r * g i .orth r) ≤ 4 := by
  have h1 := h.mean_mul .price .price
  have h2 := h.mean_mul .orth .orth
  simp only [ite_true] at h1 h2
  filter_upwards [h1.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    h2.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with i a1 a2
  have f1 := h.fine i .price
  have f2 := h.fine i .orth
  rw [avg_add _ (f1.mul f1) (f2.mul f2)]
  linarith

/-- The mean square of the increment over the magnitudes. -/
theorem avg_sq_blockInc_le {m n : ℕ} {R : Set ℝ} (ν : Measure R) [IsProbabilityMeasure ν]
    {g : Score → R → ℝ} (hg : ∀ a, Fine (g a))
    (h : (avg ν fun r => g .price r * g .price r + g .orth r * g .orth r) ≤ 4) (t : ℕ)
    (ω : Record R m n) :
    (avg ν fun r => blockInc s b g t ω r ^ 2) ≤ 4 * blockBound s b ^ 2 * score ω t ^ 2 := by
  have f1 : Fine fun r => blockInc s b g t ω r :=
    (predictable_blockInc (m := m) (n := n) s b hg).fine_app t measurable_const measurable_id
  have h1 := hg .price
  have h2 := hg .orth
  refine (avg_mono ν (f1.pow 2) ((Fine.const (blockBound s b ^ 2 * score ω t ^ 2)).mul
    ((h1.mul h1).add (h2.mul h2))) fun r => sq_blockInc_le s b g t ω r).trans ?_
  rw [avg_const_mul]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by ring))

/-- **The integral of a simple field on the record.** -/
theorem MagRegime.small_blockLin (h : MagRegime l m n νs lam ρ g c) {δ : ι → ℝ}
    (hδ : GateSmall l m n νs δ) :
    Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i), inc (gatedInc s b (g i) (δ i)) t ω) -
      blockLin s b (recEval (g i) ω) := by
  have hlim := Tendsto.const_mul (4 * blockBound s b ^ 2) hδ
  rw [mul_zero] at hlim
  refine Small.of_sq (Eventually.of_forall fun i => ?_) ?_
  · have hB := predictable_gatedInc (m := m i) (n := n i) s b (h.fine i) (δ i)
    have hc := isCyl_blockLin s b
    have fg := h.fine i
    exact of_shape
  refine squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun ω => sq_nonneg _)
    (h.eventually_second.mono fun i hi => ?_) hlim
  have hBp := predictable_blockInc (m := m i) (n := n i) s b (h.fine i)
  set D : ℕ → Record (R i) (m i) (n i) → R i → ℝ := fun t ω r =>
    (gate (δ i) ω t - 1) * blockInc s b (g i) t ω r with hD
  have hDp : Predictable D := ⟨fun t r => (pastDep_gate (δ i) t).comp₂
    (hBp.past t r) fun x y => (x - 1) * y, fun t =>
      ((fine_gate (δ i) t measurable_fst).sub (Fine.const 1)).mul (hBp.fine t)⟩
  have e : ∀ ω, (∑ t ∈ Finset.range (n i), inc (gatedInc s b (g i) (δ i)) t ω) -
      blockLin s b (recEval (g i) ω) = ∑ t ∈ Finset.range (n i), inc D t ω := fun ω => by
    rw [← sum_inc_blockInc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold inc
    split_ifs
    · simp only [hD, gatedInc]; ring
    · simp
  simp only [e]
  rw [integral_sum_inc_sq (νs i) hDp le_rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← integral_const_mul]
  refine integral_mono of_shape of_shape fun ω => ?_
  have h3 : (gate (δ i) ω t - 1) ^ 2 = 1 - gate (δ i) ω t := by
    unfold gate; split_ifs <;> norm_num
  have g3 := sub_nonneg.2 (gate_mem (δ i) ω t).2
  show avg (νs i) (fun r => D t ω r ^ 2) ≤ _
  simp only [hD, mul_pow, h3]
  rw [avg_const_mul]
  calc _ ≤ (1 - gate (δ i) ω t) * (4 * blockBound s b ^ 2 * score ω t ^ 2) :=
        mul_le_mul_of_nonneg_left (avg_sq_blockInc_le s b (νs i) (h.fine i) hi t ω) g3
    _ = _ := by ring

/-- **The energy of a simple field on the record.** -/
theorem MagRegime.small_blockEn (h : MagRegime l m n νs lam ρ g c) (hdis : BlocksDisjoint s b)
    {δ : ι → ℝ} (hδ : GateSmall l m n νs δ) :
    Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i),
      avg (νs i) fun r => gatedInc s b (g i) (δ i) t ω r ^ 2) - blockEn s b (recEval (g i) ω) := by
  -- the ungated blocks
  have h1 : Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i),
      avg (νs i) fun r => blockInc s b (g i) t ω r ^ 2) - blockEn s b (recEval (g i) ω) := by
    have hv := h.small_variance (s ×ˢ (Finset.univ : Finset Bool))
      (fun p => if p.2 then (b p.1).last else (b p.1).first)
      (fun p i ω => (if p.2 then 1 else -1) * (b p.1).coef (recEval (g i) ω))
      (fun p i => (Fine.const _).mul ((b p.1).cyl.fine (h.fine i) measurable_id))
      (C := blockBound s b) (fun p hp i ω => by
        rw [abs_mul]
        have : |(if p.2 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
        rw [this, one_mul]
        exact ((b p.1).coef_le _).trans (Finset.single_le_sum (f := fun j => (b j).bound)
          (fun j _ => (b j).bound_nonneg) (Finset.mem_product.1 hp).1))
    refine hv.congr fun i ω => ?_
    rw [integral_comb_sq]
    refine congrArg₂ _ (Finset.sum_congr rfl fun t _ => ?_) ?_
    · congr 1
      ext r
      rw [Finset.sum_product]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Block.step, Block.last,
        Block.first, elemMag]
      ring
    · rw [blockEn, ← integral_block_sq s b ρ hdis]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show _ ^ 2 = _ ^ 2
      rw [Finset.sum_product]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      ring
  -- the effect of the gate
  have h2 : Small l m n νs fun i ω => 4 * blockBound s b ^ 2 *
      ∑ t ∈ Finset.range (n i), (1 - gate (δ i) ω t) * score ω t ^ 2 := by
    have hlim := Tendsto.const_mul (4 * blockBound s b ^ 2) hδ
    rw [mul_zero] at hlim
    refine Small.of_nonneg (Eventually.of_forall fun i => of_shape) (Eventually.of_forall
      fun i ω => mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ =>
        mul_nonneg (sub_nonneg.2 (gate_mem _ ω t).2) (sq_nonneg _))) (hlim.congr fun i => ?_)
    rw [integral_const_mul, integral_finsetSum]; try exact of_shape
  have h3 : Small l m n νs fun i ω => (∑ t ∈ Finset.range (n i),
      avg (νs i) fun r => gatedInc s b (g i) (δ i) t ω r ^ 2) -
      ∑ t ∈ Finset.range (n i), avg (νs i) fun r => blockInc s b (g i) t ω r ^ 2 := by
    refine h2.mono (C := 1) (Eventually.of_forall fun i => ?_)
      (h.eventually_second.mono fun i hi ω => ?_)
    · have hB := predictable_gatedInc (m := m i) (n := n i) s b (h.fine i) (δ i)
      have hB' := predictable_blockInc (m := m i) (n := n i) s b (h.fine i)
      exact of_shape
    rw [one_mul, ← Finset.sum_sub_distrib, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ => mul_nonneg (sub_nonneg.2 (gate_mem _ ω t).2)
        (sq_nonneg _))), Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    have g2 : gate (δ i) ω t ^ 2 = gate (δ i) ω t := by unfold gate; split_ifs <;> norm_num
    have g3 := sub_nonneg.2 (gate_mem (δ i) ω t).2
    simp only [gatedInc, mul_pow, g2]
    rw [avg_const_mul, show ∀ x y : ℝ, x * y - y = -((1 - x) * y) by intros; ring, abs_neg,
      abs_of_nonneg (mul_nonneg g3 (avg_nonneg _ fun r => sq_nonneg _))]
    calc _ ≤ (1 - gate (δ i) ω t) * (4 * blockBound s b ^ 2 * score ω t ^ 2) :=
          mul_le_mul_of_nonneg_left (avg_sq_blockInc_le s b (νs i) (h.fine i) hi t ω) g3
      _ = _ := by ring
  exact (h3.add h1).congr fun i ω => by ring

end ConditionalDriftTestPower
