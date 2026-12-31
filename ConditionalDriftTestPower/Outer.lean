/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Likelihoods
public import ConditionalDriftTestPower.StepDensity
public import ConditionalDriftTestPower.GaussRegion

/-!
# Limits of the power of level tests on the record
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {lam : ℝ≥0∞}

/-! ### Blocks of simple fields -/

theorem GaussianPaths.IsPastCylinder.exists_bound {S : GaussianPaths.{u}} {t : ℝ} {g : S.Ω → ℝ}
    (h : S.IsPastCylinder lam t g) : ∃ C : ℝ, ∀ ω, |g ω| ≤ C := by
  obtain ⟨N, a, j, x, F, -, hF⟩ := h
  exact ⟨‖F‖, fun ω => by rw [hF]; exact F.norm_coe_le_norm _⟩

/-- A bounded continuous function of past path values, cut at its bound, is the value of a block. -/
theorem exists_block (S : GaussianPaths.{u}) {t : ℝ} {g : S.Ω → ℝ} (h : S.IsPastCylinder lam t g)
    (a : Score) (j : Channel lam) (lo hi : Set.Icc (0 : ℝ) 1) (hle : lo ≤ hi) (ht : t = lo.1)
    {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    ∃ b : Block lam, b.kind = a ∧ b.chan = j ∧ b.lo = lo ∧ b.hi = hi ∧ b.bound = C ∧
      ∀ (ρ : ℝ) ω, b.coef (gaussEval S ρ ω) = g ω := by
  classical
  subst ht
  obtain ⟨N, a', j', x, F, hx, hF⟩ := h
  have hne : Nonempty S.Ω := nonempty_of_isProbabilityMeasure S.P
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC hne.some)
  let e : Fin N → Elem lam := fun i => some (a' i, j' i, ⟨x i, (hx i).1, (hx i).2.trans lo.2.2⟩)
  let c : (Elem lam → ℝ) → ℝ := fun y => max (-C) (min C (F fun i => y (e i)))
  have hd : DependsOn c ((Finset.univ.image e : Finset (Elem lam)) : Set (Elem lam)) := by
    intro y y' hy
    have : (fun i => y (e i)) = fun i => y' (e i) := funext fun i => hy _ (by simp)
    simp only [c, this]
  refine ⟨⟨a, j, lo, hi, hle, c, ⟨?_, _, hd⟩, ⟨_, ?_, hd⟩, C, ?_⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact continuous_const.max (continuous_const.min
      (F.continuous.comp (continuous_pi fun i => continuous_apply _)))
  · intro e' he'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he'
    exact ⟨_, _, _, rfl, (hx i).2⟩
  · intro y
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · intro ρ ω
    have h1 := abs_le.1 (hC ω)
    have h2 : (F fun i => gaussEval S ρ ω (e i)) = g ω := (hF ω).symm
    simp only [c, h2]
    rw [min_eq_right h1.2, max_eq_right h1.1]

/-- The blocks of kind `a` of a simple field. -/
theorem exists_fieldBlocks {S : GaussianPaths.{u}} (v : SimpleField S lam) (a : Score)
    {c : Channel lam → ℝ} (hc : ∀ i, ∀ j ∈ v.supp, ∀ ω, |v.coeff i j ω| ≤ c j) :
    ∃ β : Fin v.size × Channel lam → Block lam, ∀ p ∈ Finset.univ ×ˢ v.supp,
      (β p).kind = a ∧ (β p).chan = p.2 ∧ (β p).lo.1 = v.time p.1.castSucc ∧
      (β p).hi.1 = v.time p.1.succ ∧ (β p).bound = c p.2 ∧
      ∀ (ρ : ℝ) ω, (β p).coef (gaussEval S ρ ω) = v.coeff p.1 p.2 ω := by
  have key : ∀ p ∈ Finset.univ ×ˢ v.supp, ∃ b : Block lam,
      b.kind = a ∧ b.chan = p.2 ∧ b.lo.1 = v.time p.1.castSucc ∧
      b.hi.1 = v.time p.1.succ ∧ b.bound = c p.2 ∧
      ∀ (ρ : ℝ) ω, b.coef (gaussEval S ρ ω) = v.coeff p.1 p.2 ω := fun p hp => by
    obtain ⟨b, h1, h2, h3, h4, h5, h6⟩ := exists_block S (v.coeff_past p.1 p.2) a p.2
      ⟨_, v.time_mem p.1.castSucc⟩ ⟨_, v.time_mem p.1.succ⟩
      (v.time_strictMono.monotone p.1.castSucc_lt_succ.le) rfl
      (hc p.1 p.2 (Finset.mem_product.1 hp).2)
    exact ⟨b, h1, h2, by rw [h3], by rw [h4], h5, h6⟩
  have hne : Nonempty (Block lam) := ⟨⟨a, ⟨1, le_rfl, fun _ => rfl⟩, 0, 0, le_rfl, fun _ => 0,
    IsCyl.const 0, ⟨∅, by simp, fun _ _ _ => rfl⟩, 0, fun _ => by simp⟩⟩
  choose! β hβ using key
  exact ⟨β, hβ⟩

theorem fieldBlocks_disjoint {S : GaussianPaths.{u}} (v : SimpleField S lam)
    {β : Fin v.size × Channel lam → Block lam}
    (hβ : ∀ p ∈ Finset.univ ×ˢ v.supp, (β p).chan = p.2 ∧ (β p).lo.1 = v.time p.1.castSucc ∧
      (β p).hi.1 = v.time p.1.succ) : BlocksDisjoint (Finset.univ ×ˢ v.supp) β := by
  intro p hp q hq hpq
  right
  by_cases hc : p.2 = q.2
  · right
    have hi : p.1 ≠ q.1 := fun h => hpq (Prod.ext h hc)
    have key : ∀ p ∈ Finset.univ ×ˢ v.supp, ∀ q ∈ Finset.univ ×ˢ v.supp, p.1 < q.1 →
        (β p).hi ≤ (β q).lo := fun p hp q hq h => by
      show (β p).hi.1 ≤ (β q).lo.1
      rw [(hβ p hp).2.2, (hβ q hq).2.1]
      exact v.time_strictMono.monotone (Fin.succ_le_castSucc_iff.2 h)
    rcases lt_or_gt_of_ne hi with h | h
    · exact Or.inl (key p hp q hq h)
    · exact Or.inr (key q hq p hp h)
  · left; rw [(hβ p hp).1, (hβ q hq).1]; exact hc

theorem fieldBlocks_lin {S : GaussianPaths.{u}} (v : SimpleField S lam) (a : Score)
    {β : Fin v.size × Channel lam → Block lam} (ρ : ℝ)
    (hβ : ∀ p ∈ Finset.univ ×ˢ v.supp, (β p).kind = a ∧ (β p).chan = p.2 ∧
      (β p).lo.1 = v.time p.1.castSucc ∧ (β p).hi.1 = v.time p.1.succ ∧
      ∀ ω, (β p).coef (gaussEval S ρ ω) = v.coeff p.1 p.2 ω) (ω : S.Ω) :
    blockLin (Finset.univ ×ˢ v.supp) β (gaussEval S ρ ω) = v.integral a ω ∧
      blockEn (Finset.univ ×ˢ v.supp) β (gaussEval S ρ ω) = v.energy ω := by
  constructor
  · rw [SimpleField.integral, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := hβ p hp
    simp only [Block.last, Block.first, gaussEval]
    rw [h1, h2, h3, h4, h5]
  · rw [SimpleField.energy, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := hβ p hp
    rw [Block.mass, h2, h3, h4, h5]

/-! ### Null laws given by blocks -/

/-- The declared bound of each price block is at most the drift bound of its channel. -/
def BlocksBounded {J : Type*} (ζ : ℝ) (s : Finset J) (b : J → Block lam) : Prop :=
  ∀ j ∈ s, (b j).kind = .price → (b j).bound ≤ driftBound ζ lam (b j).chan.1

theorem step_mul_step {R : Set ℝ} {m n : ℕ} {b b' : Block lam} (g : Score → R → ℝ) (hk : b.kind = b'.kind)
    (h : b.kind ≠ b'.kind ∨ b.chan ≠ b'.chan ∨ b.hi ≤ b'.lo ∨ b'.hi ≤ b.lo) (ω : Record R m n)
    (t : ℕ) : b.step g ω t * b'.step g ω t = 0 := by
  simp only [Block.step, Block.elemCoef_sub]
  have fl : ∀ x y : Set.Icc (0 : ℝ) 1, x ≤ y → ⌊(n : ℝ) * x.1⌋₊ ≤ ⌊(n : ℝ) * y.1⌋₊ := fun x y hxy =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left hxy n.cast_nonneg)
  by_cases h1 : ⌊(n : ℝ) * b.lo.1⌋₊ ≤ t ∧ t < ⌊(n : ℝ) * b.hi.1⌋₊
  · by_cases h2 : ⌊(n : ℝ) * b'.lo.1⌋₊ ≤ t ∧ t < ⌊(n : ℝ) * b'.hi.1⌋₊
    · rcases h with h | h | h | h
      · exact absurd hk h
      · simp only [h1, h2, and_self, ite_true]
        rw [mul_mul_mul_comm, chanScore_mul_of_ne h, mul_zero]
      · have := fl _ _ h; omega
      · have := fl _ _ h; omega
    · simp [h2]
  · simp [h1]

theorem abs_sum_le_of_orthogonal {J : Type*} (s : Finset J) (x : J → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → x j * x k = 0) (h : ∀ j ∈ s, |x j| ≤ M) :
    |∑ j ∈ s, x j| ≤ M := by
  by_cases hx : ∃ j ∈ s, x j ≠ 0
  · obtain ⟨j, hj, hne⟩ := hx
    rw [Finset.sum_eq_single_of_mem j hj fun k hk hkj =>
      (mul_eq_zero.1 (h0 j hj k hk hkj.symm)).resolve_left hne]
    exact h j hj
  · push Not at hx
    rw [Finset.sum_eq_zero hx, abs_zero]; exact hM

/-- The drift bound times the score of a channel is at most the bound `κ`. -/
theorem driftBound_mul_chanScore_le {ζ : ℝ} (hζ : 0 ≤ ζ) (j : Channel lam) {R : Set ℝ} {m n : ℕ}
    (ω : Record R m n) (t : ℕ) :
    driftBound ζ lam j.1 * |chanScore lam j.1 ω t| ≤ driftCap ζ m n := by
  have hκ : 0 ≤ driftCap ζ m n := div_nonneg hζ (Real.sqrt_nonneg _)
  by_cases ht : lam = ⊤
  · subst ht; simp [driftBound, hκ]
  by_cases hs : Sel lam j.1 (wordSum (lineSign ω) m t)
  · have hT : (wordSum (lineSign ω) m t).natAbs = j.1 := hs.resolve_left ht
    have hT' : |(wordSum (lineSign ω) m t : ℝ)| = j.1 := by
      rw [← hT, Nat.cast_natAbs, Int.cast_abs]
    rw [chanScore, ite_eq_left hs, score, abs_div, hT', abs_of_nonneg (Real.sqrt_nonneg _),
      driftCap]
    have hj : (0 : ℝ) < j.1 := by exact_mod_cast j.2.1
    by_cases h0 : lam = 0
    · have : j.1 = 1 := j.2.2 (Or.inl h0)
      simp only [driftBound, h0, ite_true, this]
      rw [Nat.cast_one, mul_one_div]
    · simp only [driftBound, h0, ht, ite_false]
      refine le_of_eq ?_
      field_simp
  · rw [chanScore, ite_eq_right hs, abs_zero, mul_zero]; exact hκ

/-- The sum of the price coefficients at one step is at most `κ`. -/
theorem abs_sum_price_le {ζ : ℝ} (hζ : 0 ≤ ζ) {J : Type*} {s : Finset J} {b : J → Block lam}
    (hdis : BlocksDisjoint s b) (hbd : BlocksBounded ζ s b) {R : Set ℝ} {m n : ℕ} (g : Score → R → ℝ)
    (ω : Record R m n) (t : ℕ) :
    |∑ j ∈ s, if (b j).kind = .price then (b j).step g ω t else 0| ≤ driftCap ζ m n := by
  have hκ : 0 ≤ driftCap ζ m n := div_nonneg hζ (Real.sqrt_nonneg _)
  refine abs_sum_le_of_orthogonal s _ hκ (fun j hj k hk hjk => ?_) fun j hj => ?_
  · by_cases h1 : (b j).kind = .price <;> by_cases h2 : (b k).kind = .price <;>
      simp only [h1, h2, ite_true, ite_false, mul_zero, zero_mul]
    exact step_mul_step g (h1.trans h2.symm) (hdis j hj k hk hjk) ω t
  · split_ifs with h1
    · refine le_trans ?_ (driftBound_mul_chanScore_le hζ (b j).chan ω t)
      rw [Block.step, abs_mul, Block.elemCoef_sub]
      refine mul_le_mul (((b j).coef_le _).trans (hbd j hj h1)) ?_ (abs_nonneg _)
        ((b j).bound_nonneg.trans (hbd j hj h1))
      split_ifs <;> simp
    · simpa using hκ

/-- The factors `g` of the scores are calibrated to the magnitude law `ν`: `ν` has a finite second
moment, the price factor has a mean product with the standardized magnitude in `[0, 1]`, and the
orthogonal factor has mean product zero with the magnitude. -/
structure Calibrated {R : Set ℝ} (ν : Measure R) (g : Score → R → ℝ) : Prop where
  moment : Integrable (fun r : R => (r : ℝ) ^ 2) ν
  price : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∫ r, g .price r * (r : ℝ) ∂ν = s * √(secondMoment ν)
  orth : ∫ r, g .orth r * (r : ℝ) ∂ν = 0

theorem integrable_magnitude {R : Set ℝ} {ν : Measure R} [IsProbabilityMeasure ν]
    (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν) : Integrable (fun r : R => (r : ℝ)) ν :=
  ((memLp_two_iff_integrable_sq measurable_subtype_coe.aestronglyMeasurable).2 h2).integrable
    one_le_two

/-- The conditional price moments for the step density `1 + s B_t(r)`. -/
theorem integral_signStep {R : Set ℝ} {m n : ℕ} (ν : Measure R) [IsProbabilityMeasure ν]
    (h2 : Integrable (fun r : R => (r : ℝ) ^ 2) ν) {B : ℕ → Record R m n → R → ℝ}
    (hB : Predictable B) (t : ℕ) (ω : Record R m n) :
    ∫ a, signStep B t ω a * pairPrice a ∂stepLaw ν = ∫ r, B t ω r * (r : ℝ) ∂ν ∧
      ∫ a, signStep B t ω a * pairPrice a ^ 2 ∂stepLaw ν = secondMoment ν := by
  have f : Fine fun a : ℤˣ × R => signStep B t ω a := by unfold signStep; exact of_shape
  constructor
  · rw [integral_stepLaw ν (f.mul_integrable (integrable_pairPrice h2))]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [signStep, pairPrice, Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg]
    ring
  · rw [integral_stepLaw ν (f.mul_integrable (integrable_pairPrice_sq h2)), secondMoment]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [signStep, pairPrice, Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg]
    ring

/-- **The simple null laws on the record.** Let `ζ ≥ 0`. Let the factors be bounded, measurable and
calibrated, and let the blocks be disjoint, with the declared bound of each price block at most the
drift bound of its channel. If all gated increments have absolute value at most `1 / 2`, the law that
they define satisfies the null hypothesis. -/
theorem isNullLaw_blocks {R : Set ℝ} (ν : Measure R) [IsProbabilityMeasure ν] {g : Score → R → ℝ}
    (hg : ∀ a, Fine (g a)) (hcal : Calibrated ν g) {ζ : ℝ}
    (hζ : 0 ≤ ζ) {J : Type*} {s : Finset J} {b : J → Block lam} (hdis : BlocksDisjoint s b)
    (hbd : BlocksBounded ζ s b) {m n : ℕ} {δ : ℝ}
    (hb : ∀ t (ω : Record R m n) r, |gatedInc s b g δ t ω r| ≤ 1 / 2) :
    IsNullLaw ζ (lawOf (m := m) (n := n) ν (signStep (gatedInc s b g δ))) := by
  have hBp := predictable_gatedInc (m := m) (n := n) s b hg δ
  refine (isStep_signStep ν hBp hb).isNullLaw hcal.moment fun t ω => ?_
  obtain ⟨e1, e2⟩ := integral_signStep ν hcal.moment hBp t ω
  obtain ⟨q, hq0, hq1, hq⟩ := hcal.price
  have hi := integrable_magnitude hcal.moment
  have e : ∫ r, gatedInc s b g δ t ω r * (r : ℝ) ∂ν = gate δ ω t * q *
      (∑ j ∈ s, if (b j).kind = .price then (b j).step g ω t else 0) * √(secondMoment ν) := by
    have e1 : (fun r : R => gatedInc s b g δ t ω r * (r : ℝ)) = fun r => gate δ ω t *
        ∑ j ∈ s, (b j).step g ω t * (g (b j).kind r * r) := by
      ext r
      rw [gatedInc, blockInc, mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, integral_const_mul, integral_finsetSum _ fun j _ =>
      ((hg (b j).kind).mul_integrable hi).const_mul _]
    have e3 : ∀ j ∈ s, ∫ r, (b j).step g ω t * (g (b j).kind r * (r : ℝ)) ∂ν =
        (if (b j).kind = .price then (b j).step g ω t else 0) * (q * √(secondMoment ν)) :=
      fun j _ => by
        rw [integral_const_mul]
        rcases h : (b j).kind with _ | _
        · rw [hq]; simp
        · rw [hcal.orth]; simp
    rw [Finset.sum_congr rfl e3, ← Finset.sum_mul]
    ring
  rw [e1, e2, e, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (gate_mem δ ω t).1 hq0),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left hq0 (gate_mem δ ω t).2).trans hq1)).trans (abs_sum_price_le hζ hdis hbd g ω t))
    (Real.sqrt_nonneg _)

/-! ### Limits of the power of level tests -/

variable {l : Filter ℕ} {m n : ℕ → ℕ} {R : ℕ → Set ℝ} {νs : ∀ i, Measure (R i)}
  [∀ i, IsProbabilityMeasure (νs i)] {ρ : ℝ} {g : ∀ i, Score → R i → ℝ} {ct : ℕ → ℝ}

/-- The simple null densities on the record. -/
theorem exists_null_likelihood (S : GaussianPaths.{u})
    (h : MagRegime l m n νs lam ρ g ct)
    (hcal : ∀ i, Calibrated (νs i) (g i)) {ζ : ℝ} (hζ : 0 ≤ ζ) (u w : SimpleField S lam) :
    ∃ (ψ : ∀ i, Record (R i) (m i) (n i) → ℝ) (b : (Elem lam → ℝ) → ℝ),
      Follows l m n νs g S ρ ψ b ∧ (∀ ω, nullDensity u w ω = Real.exp (b (gaussEval S ρ ω))) ∧
      (u.IsBounded ζ → ∀ (α : ℝ) (φ : ∀ i, Record (R i) (m i) (n i) → ℝ),
        ∀ᶠ i in l, IsLevelTest α ζ (φ i) →
          ∫ ω, ψ i ω * φ i ω ∂fairLaw (m i) (n i) (νs i) ≤ α) := by
  classical
  have hu : ∃ c : Channel lam → ℝ, (∀ i, ∀ j ∈ u.supp, ∀ ω, |u.coeff i j ω| ≤ c j) ∧
      (u.IsBounded ζ → ∀ j, c j = driftBound ζ lam j.1) := by
    by_cases hb : u.IsBounded ζ
    · exact ⟨fun j => driftBound ζ lam j.1, hb, fun _ _ => rfl⟩
    · choose C hC using fun i j => (u.coeff_past i j).exists_bound
      refine ⟨fun j => ∑ i : Fin u.size, |C i j|, fun i j _ ω => ((hC i j ω).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun i => |C i j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)), fun h => absurd h hb⟩
  have hw : ∃ c : Channel lam → ℝ, ∀ i, ∀ j ∈ w.supp, ∀ ω, |w.coeff i j ω| ≤ c j := by
    choose C hC using fun i j => (w.coeff_past i j).exists_bound
    exact ⟨fun j => ∑ i : Fin w.size, |C i j|, fun i j _ ω => ((hC i j ω).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |C i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))⟩
  obtain ⟨c, hc, hc'⟩ := hu
  obtain ⟨c₂, hc₂⟩ := hw
  obtain ⟨β, hβ⟩ := exists_fieldBlocks u .price hc
  obtain ⟨β₂, hβ₂⟩ := exists_fieldBlocks w .orth hc₂
  set s := ((Finset.univ : Finset (Fin u.size)) ×ˢ u.supp).disjSum
    ((Finset.univ : Finset (Fin w.size)) ×ˢ w.supp) with hs
  set b := Sum.elim β β₂ with hb
  have hdis : BlocksDisjoint s b := by
    have d1 := fieldBlocks_disjoint u fun p hp =>
      ⟨(hβ p hp).2.1, (hβ p hp).2.2.1, (hβ p hp).2.2.2.1⟩
    have d2 := fieldBlocks_disjoint w fun p hp =>
      ⟨(hβ₂ p hp).2.1, (hβ₂ p hp).2.2.1, (hβ₂ p hp).2.2.2.1⟩
    rintro (p | p) hp (q | q) hq hpq
    · exact d1 p (Finset.inl_mem_disjSum.1 hp) q (Finset.inl_mem_disjSum.1 hq)
        fun h => hpq (congrArg _ h)
    · left
      rw [hb, Sum.elim_inl, Sum.elim_inr, (hβ p (Finset.inl_mem_disjSum.1 hp)).1,
        (hβ₂ q (Finset.inr_mem_disjSum.1 hq)).1]
      exact nofun
    · left
      rw [hb, Sum.elim_inl, Sum.elim_inr, (hβ q (Finset.inl_mem_disjSum.1 hq)).1,
        (hβ₂ p (Finset.inr_mem_disjSum.1 hp)).1]
      exact nofun
    · exact d2 p (Finset.inr_mem_disjSum.1 hp) q (Finset.inr_mem_disjSum.1 hq)
        fun h => hpq (congrArg _ h)
  have hZ : ∀ ω, nullDensity u w ω =
      Real.exp (blockLin s b (gaussEval S ρ ω) - blockEn s b (gaussEval S ρ ω) / 2) := fun ω => by
    obtain ⟨a1, a2⟩ := fieldBlocks_lin u .price ρ (fun p hp => ⟨(hβ p hp).1, (hβ p hp).2.1,
      (hβ p hp).2.2.1, (hβ p hp).2.2.2.1, (hβ p hp).2.2.2.2.2 ρ⟩) ω
    obtain ⟨a3, a4⟩ := fieldBlocks_lin w .orth ρ (fun p hp => ⟨(hβ₂ p hp).1, (hβ₂ p hp).2.1,
      (hβ₂ p hp).2.2.1, (hβ₂ p hp).2.2.2.1, (hβ₂ p hp).2.2.2.2.2 ρ⟩) ω
    rw [nullDensity, ← a1, ← a2, ← a3, ← a4]
    simp only [blockLin, blockEn, hs, hb, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
  have hZ' : (fun ω => Real.exp (blockLin s b (gaussEval S ρ ω) -
      blockEn s b (gaussEval S ρ ω) / 2)) = nullDensity u w := funext fun ω => (hZ ω).symm
  obtain ⟨δ, hδ, hle, hF⟩ := h.follows_blocks S s b hdis (hZ' ▸ memLp_nullDensity u w)
    (hZ' ▸ integral_nullDensity u w)
  refine ⟨_, _, hF, hZ, fun hub α φ => ?_⟩
  have hbd : BlocksBounded ζ s b := by
    rintro (p | p) hp hk
    · obtain ⟨-, h2, -, -, h5, -⟩ := hβ p (Finset.inl_mem_disjSum.1 hp)
      rw [hb, Sum.elim_inl, h2, h5, hc' hub]
    · rw [hb, Sum.elim_inr, (hβ₂ p (Finset.inr_mem_disjSum.1 hp)).1] at hk
      exact absurd hk nofun
  filter_upwards [hle] with i hi hφ
  rw [← (isStep_signStep (νs i) (predictable_gatedInc s b (h.fine i) _) hi).integral_lawOf]
  exact hφ.2 _ (isNullLaw_blocks (νs i) (h.fine i) (hcal i) hζ hdis hbd hi)

/-- Two likelihoods that follow the same Gaussian likelihood give the same limits. -/
theorem Follows.tendsto_sub {S : GaussianPaths.{u}}
    (hreg : MagRegime atTop m n νs lam ρ g ct) (hl : l ≤ atTop)
    {ψ ψ' : ∀ i, Record (R i) (m i) (n i) → ℝ} {b : (Elem lam → ℝ) → ℝ}
    (h : Follows l m n νs g S ρ ψ b) (h' : Follows l m n νs g S ρ ψ' b) :
    Small l m n νs fun i ω => ψ i ω - ψ' i ω := by
  refine ⟨(h.fine.and h'.fine).mono fun i hi => hi.1.sub hi.2, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M := ∫ ω, Real.exp (b (gaussEval S ρ ω)) ^ 2 ∂S.P
  have hM : 0 ≤ M := integral_nonneg fun ω => sq_nonneg _
  set K := 8 * (M + 1) / ε with hK'
  have hK : 0 < K := by positivity
  have hMK : M / K ≤ ε / 8 := by
    rw [div_le_iff₀ hK, hK']; field_simp; linarith
  filter_upwards [h.approx hreg hl hK (by positivity : 0 < ε / 8),
    h'.approx hreg hl hK (by positivity : 0 < ε / 8), h.fine, h'.fine] with i h1 h2 f1 f2
  have fg := hreg.fine i
  have fb := h.cyl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
  have pt : ∀ ω, |ψ i ω - ψ' i ω| ≤ |ψ i ω - min (Real.exp (b (recEval (g i) ω))) K| +
      |ψ' i ω - min (Real.exp (b (recEval (g i) ω))) K| := fun ω => by
    refine (abs_sub_le _ (min (Real.exp (b (recEval (g i) ω))) K) _).trans (le_of_eq ?_)
    rw [abs_sub_comm (min _ _)]
  refine (integral_mono of_shape of_shape pt).trans_lt ?_
  rw [integral_add] <;> try exact of_shape
  linarith

theorem IsTest.fine {R : Set ℝ} {m n : ℕ} {φ : Record R m n → ℝ} (h : IsTest φ) : Fine φ :=
  ⟨h.1, 1, fun ω => abs_le.2 ⟨by linarith [(h.2 ω).1], (h.2 ω).2⟩⟩

theorem abs_integral_mul_test_le {R : Set ℝ} {m n : ℕ} (ν : Measure R) [IsProbabilityMeasure ν]
    {ψ : Record R m n → ℝ} (fψ : Fine ψ) {φ : Record R m n → ℝ} (h : IsTest φ) :
    |∫ ω, ψ ω * φ ω ∂fairLaw m n ν| ≤ ∫ ω, |ψ ω| ∂fairLaw m n ν :=
  abs_integral_le_integral_abs.trans (integral_mono ((fψ.mul h.fine).abs.integrable _)
    (fψ.abs.integrable _) fun ω => by
      show |_ * _| ≤ _
      rw [abs_mul, abs_of_nonneg (h.2 ω).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (h.2 ω).2)

/-- **Every limit of power functions of level tests is the power curve of a feasible Gaussian
test.** Let `ζ ≥ 0`. Along an ultrafilter that follows a regime with limits `(λ, ρ)` and calibrated
factors, the power functions of level-`α` tests converge, also at convergent strengths, to a
Gaussian power curve at `(λ, ρ)`. -/
theorem exists_region_limit (S : GaussianPaths.{u})
    {α ζ : ℝ} (hζ : 0 ≤ ζ) (hreg : MagRegime atTop m n νs lam ρ g ct)
    (hcal : ∀ i, Calibrated (νs i) (g i)) (U : Ultrafilter ℕ) (hl : (U : Filter ℕ) ≤ atTop)
    {φ : ∀ i, Record (R i) (m i) (n i) → ℝ} (hφ : ∀ᶠ i in (U : Filter ℕ), IsLevelTest α ζ (φ i)) :
    ∃ p ∈ S.region α ζ lam ρ, ∀ (τs : ℕ → ℝ≥0) (τ : ℝ≥0), Tendsto τs U (𝓝 τ) →
      Tendsto (fun i => power (νs i) (φ i) (τs i)) U (𝓝 (p τ)) := by
  classical
  have h := hreg.mono hl
  -- the likelihoods and their limits
  have hall : ∀ c : (SimpleField S lam × SimpleField S lam) ⊕ ℝ≥0,
      ∃ (ψ : ∀ i, Record (R i) (m i) (n i) → ℝ) (b : (Elem lam → ℝ) → ℝ),
        Follows U m n νs g S ρ ψ b ∧
        (∀ ω, momentFun S lam ρ c ω = Real.exp (b (gaussEval S ρ ω))) ∧
        (∀ u w, c = .inl (u, w) → u.IsBounded ζ → ∀ᶠ i in (U : Filter ℕ),
          ∫ ω, ψ i ω * φ i ω ∂fairLaw (m i) (n i) (νs i) ≤ α) ∧
        ∀ τ, c = .inr τ → ψ = (fun i => mixLik (noiseMean (m i) (n i) τ)) ∧
          b = fun x => τ * x none - (τ : ℝ) ^ 2 / 2 := by
    rintro (⟨u, w⟩ | τ)
    · obtain ⟨ψ, b, h1, h2, h3⟩ := exists_null_likelihood S h hcal hζ u w
      refine ⟨ψ, b, h1, h2, ?_, nofun⟩
      rintro u' w' e hu
      obtain ⟨rfl, rfl⟩ : u = u' ∧ w = w' := by simpa using e
      filter_upwards [h3 hu α φ, hφ] with i a1 a2 using a1 a2
    · refine ⟨_, _, h.follows_alternative S (tendsto_const_nhds (x := τ)), fun ω => rfl,
        nofun, ?_⟩
      rintro τ' e
      obtain rfl : τ = τ' := by simpa using e
      exact ⟨rfl, rfl⟩
  choose ψ b hF hm hnull halt using hall
  have hlim : ∀ c, ∃ y, Tendsto (fun i => ∫ ω, ψ c i ω * φ i ω ∂fairLaw (m i) (n i) (νs i)) U
      (𝓝 y) := fun c => by
    refine exists_ultrafilter_limit U (C := 1) ?_
    obtain ⟨A, hA, -⟩ := (hF c).log
    filter_upwards [hφ, (hF c).record_one, hA, (hF c).fine] with i h1 h2 h3 f1
    refine (abs_integral_mul_test_le (νs i) f1 h1.1).trans (le_of_eq ?_)
    rw [← h2]
    exact integral_congr_ae (ae_of_all _ fun ω =>
      abs_of_nonneg (by rw [h3 ω]; exact (Real.exp_pos _).le))
  choose ℓ hℓ using hlim
  obtain ⟨p, hp, hpτ⟩ := exists_region_of_moments (S := S) hreg.rho_mem' (α := α) (ζ := ζ) ℓ (fun a => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hle := eventually_combo_le hreg hl a.support a (ψ := ψ) (b := b)
      (fun c _ => hF c) hε
    have ht : Tendsto (fun i => ∑ c ∈ a.support, a c *
        ∫ ω, ψ c i ω * φ i ω ∂fairLaw (m i) (n i) (νs i)) U (𝓝 (∑ c ∈ a.support, a c * ℓ c)) :=
      tendsto_finsetSum _ fun c _ => (hℓ c).const_mul _
    refine le_of_tendsto ht ?_
    have hfine : ∀ᶠ i in (U : Filter ℕ), ∀ c ∈ a.support, Fine (ψ c i) :=
      (Finset.eventually_all a.support).2 fun c _ => (hF c).fine
    filter_upwards [hle, hφ, hfine] with i h1 h2 f1
    have fφ := h2.1.fine
    have f2 : Fine fun ω => ∑ c ∈ a.support, a c * ψ c i ω :=
      Fine.sum _ fun c hc => (Fine.const _).mul (f1 c hc)
    have e1 : ∀ ω, (a.sum fun c t => t * momentFun S lam ρ c ω) =
        ∑ c ∈ a.support, a c * Real.exp (b c (gaussEval S ρ ω)) := fun ω =>
      Finset.sum_congr rfl fun c _ => by
        show a c * momentFun S lam ρ c ω = _
        rw [hm]
    simp only [e1]
    refine le_trans ?_ h1
    calc _ = ∫ ω, (∑ c ∈ a.support, a c * ψ c i ω) * φ i ω ∂fairLaw (m i) (n i) (νs i) := by
          simp only [Finset.sum_mul]
          rw [integral_finsetSum _ fun c hc =>
            (((Fine.const _).mul (f1 c hc)).mul fφ).integrable _]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun ω => by ring)
      _ ≤ _ := integral_mono of_shape of_shape fun ω => by
          have g0 := h2.1.2 ω
          show _ * _ ≤ max _ _
          rcases le_total 0 (∑ c ∈ a.support, a c * ψ c i ω) with g | g
          · exact (mul_le_of_le_one_right g g0.2).trans (le_max_left _ _)
          · exact (mul_nonpos_of_nonpos_of_nonneg g g0.1).trans (le_max_right _ _))
    (fun u w hu => le_of_tendsto (hℓ (.inl (u, w))) (hnull _ u w rfl hu))
  refine ⟨p, hp, fun τs τ hτ => ?_⟩
  obtain ⟨e1, e2⟩ := halt (.inr τ) τ rfl
  have h1 := hF (.inr τ)
  have h2 := h.follows_alternative S hτ
  rw [← e2] at h2
  have h3 := h2.tendsto_sub hreg hl h1
  have h4 : Tendsto (fun i => ∫ ω, mixLik (noiseMean (m i) (n i) (τs i)) ω * φ i ω
      ∂fairLaw (m i) (n i) (νs i) - ∫ ω, ψ (.inr τ) i ω * φ i ω ∂fairLaw (m i) (n i) (νs i)) U
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h3.lim
    filter_upwards [hφ, h1.fine, h3.fine] with i hi f1 f3
    have fφ := hi.1.fine
    rw [← integral_sub, Real.norm_eq_abs] <;> try exact of_shape
    refine le_trans (le_of_eq ?_) (abs_integral_mul_test_le (νs i) f3 hi.1)
    congr 1
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have h5 := h4.add (hℓ (.inr τ))
  rw [zero_add, ← hpτ τ] at h5
  refine h5.congr' (hφ.mono fun i hi => ?_)
  show _ = power (νs i) (φ i) (τs i)
  rw [sub_add_cancel, power_eq_mixLik _ hi.1.fine]

end ConditionalDriftTestPower
