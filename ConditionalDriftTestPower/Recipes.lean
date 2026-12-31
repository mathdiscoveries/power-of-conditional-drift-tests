/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.GainLimit
public import ConditionalDriftTestPower.Hedge
public import ConditionalDriftTestPower.FairRecord
public import ConditionalDriftTestPower.Crash

/-!
# Tests of level `α` that approach a Gaussian test
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {lam : ℝ≥0∞}

section Blocks

variable {J : Type*} (s : Finset J) (b : J → Block lam)

theorem memLp_blockLin (S : GaussianPaths.{u}) (ρ : ℝ) :
    MemLp (fun ω => blockLin s b (gaussEval S ρ ω)) 2 S.P := by
  refine memLp_finsetSum _ fun j _ => ?_
  have h : MemLp (fun ω => gaussEval S ρ ω (b j).last - gaussEval S ρ ω (b j).first) 2 S.P :=
    (Wiener.memLp_path S lam _ _ _).sub (Wiener.memLp_path S lam _ _ _)
  refine MemLp.of_le_mul (c := (b j).bound) h
    ((measurable_cyl S ρ (b j).cyl).mul ((measurable_gaussEval S ρ _).sub
      (measurable_gaussEval S ρ _))).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((b j).coef_le _) (abs_nonneg _)

variable {m n : ℕ → ℕ} {R : ℕ → Set ℝ} {νs : ∀ i, Measure (R i)} [∀ i, IsProbabilityMeasure (νs i)]
  {ρ : ℝ} {g : ∀ i, Score → R i → ℝ} {c : ℕ → ℝ}

/-- The integrals of the blocks have bounded second moments along the record. -/
theorem MagRegime.blockLin_sq_le (h : MagRegime atTop m n νs lam ρ g c) :
    ∀ᶠ i in atTop, ∫ ω, blockLin s b (recEval (g i) ω) ^ 2 ∂fairLaw (m i) (n i) (νs i) ≤
      4 * blockBound s b ^ 2 * 2 := by
  filter_upwards [eventually_sum_sq_le h.toClockRegime νs, h.eventually_second] with i hi h2
  have hB := predictable_blockInc (m := m i) (n := n i) s b (h.fine i)
  simp only [← sum_inc_blockInc]
  rw [integral_sum_inc_sq (νs i) hB le_rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4 * blockBound s b ^ 2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← integral_const_mul]
  have f1 : Fine fun ω : Record (R i) (m i) (n i) => 4 * blockBound s b ^ 2 * score ω t ^ 2 :=
    (Fine.const _).mul ((fine_score t measurable_id).pow 2)
  exact integral_mono (by measurability) (f1.integrable _) fun ω => avg_sq_blockInc_le s b (νs i) (h.fine i) h2 t ω

/-- **The mean loss without stops.** A bound `L` for the mean of the negative part of
`α + blockLin - blockCost` in the Gaussian model holds eventually, up to `ε`, on the record with
fair signs. `MagRegime.small_gain` compares `blockLin - blockCost` with the gains on the record. -/
theorem MagRegime.eventually_loss_le (S : GaussianPaths.{u})
    (h : MagRegime atTop m n νs lam ρ g c) {α ζ : ℝ} (hα : 0 ≤ α) (hζ : 0 ≤ ζ) {L ε : ℝ} (hε : 0 < ε)
    (hL : ∫ ω, max (-(α + (blockLin s b (gaussEval S ρ ω) - blockCost s b ζ (gaussEval S ρ ω)))) 0
      ∂S.P ≤ L) :
    ∀ᶠ i in atTop, ∫ ω, max (-(α + (blockLin s b (recEval (g i) ω) - blockCost s b ζ (recEval (g i) ω)))) 0
      ∂fairLaw (m i) (n i) (νs i) ≤ L + ε := by
  obtain ⟨Cc, hCc0, hCc⟩ := exists_blockCost_le s b hζ
  set C : ℝ := 4 * blockBound s b ^ 2 * 2 with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hC := h.blockLin_sq_le s b
  set Z : (Elem lam → ℝ) → ℝ := fun x => max (-(α + (blockLin s b x - blockCost s b ζ x))) 0 with hZ
  have hZc : IsCyl Z := ((isCyl_blockLin s b).sub (isCyl_blockCost s b ζ)).comp
    (f := fun x => max (-(α + x)) 0) (by fun_prop)
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => le_max_right _ _
  have hZle : ∀ x, Z x ≤ |blockLin s b x| + Cc := fun x => by
    refine max_le ?_ (by positivity)
    have := (abs_le.1 (hCc x)).2
    have := neg_abs_le (blockLin s b x)
    linarith
  have hZ2 : ∀ x, Z x ^ 2 ≤ 2 * blockLin s b x ^ 2 + 2 * Cc ^ 2 := fun x => by
    have h1 := pow_le_pow_left₀ (hZ0 x) (hZle x) 2
    nlinarith [sq_abs (blockLin s b x), sq_nonneg (|blockLin s b x| - Cc)]
  set K : ℝ := 2 * (2 * C + 2 * Cc ^ 2 + 1) / ε with hK'
  have hK : 0 < K := by positivity
  have hKε : (2 * C + 2 * Cc ^ 2) / K ≤ ε / 2 := by
    rw [div_le_iff₀ hK, hK']; field_simp; linarith
  have hlim := h.tendsto_cyl le_rfl S
    (hZc.comp (f := fun x => min x K) (by fun_prop)) (C := K) fun x => by
      rw [abs_of_nonneg (le_min (hZ0 x) hK.le)]; exact min_le_right _ _
  have hZi : Integrable (fun ω => Z (gaussEval S ρ ω)) S.P := by
    refine Integrable.mono' (((memLp_blockLin s b S ρ).integrable one_le_two).abs.add
      (integrable_const Cc)) (measurable_cyl S ρ hZc).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ0 _)]; exact hZle _
  have hG : ∫ ω, min (Z (gaussEval S ρ ω)) K ∂S.P ≤ L :=
    (integral_mono_of_nonneg (ae_of_all _ fun ω => le_min (hZ0 _) hK.le) hZi
      (ae_of_all _ fun ω => min_le_left _ _)).trans hL
  filter_upwards [hC, hlim.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))] with i h1 h2
  have fl : Fine fun ω : Record (R i) (m i) (n i) => blockLin s b (recEval (g i) ω) :=
    (isCyl_blockLin s b).fine (h.fine i) measurable_id
  have fZ : Fine fun ω : Record (R i) (m i) (n i) => Z (recEval (g i) ω) :=
    hZc.fine (h.fine i) measurable_id
  have f1 : Fine fun ω : Record (R i) (m i) (n i) => min (Z (recEval (g i) ω)) K :=
    fZ.min (Fine.const _)
  have f2 : Fine fun ω : Record (R i) (m i) (n i) => 2 * blockLin s b (recEval (g i) ω) ^ 2 :=
    (Fine.const _).mul (fl.pow 2)
  have f3 : Fine fun ω : Record (R i) (m i) (n i) =>
      2 * blockLin s b (recEval (g i) ω) ^ 2 + 2 * Cc ^ 2 := f2.add (Fine.const _)
  have pt : ∀ ω : Record (R i) (m i) (n i), Z (recEval (g i) ω) ≤ min (Z (recEval (g i) ω)) K +
      (2 * blockLin s b (recEval (g i) ω) ^ 2 + 2 * Cc ^ 2) / K := fun ω => by
    have h3 := hZ2 (recEval (g i) ω)
    have h4 := hZ0 (recEval (g i) ω)
    rcases le_total (Z (recEval (g i) ω)) K with h5 | h5
    · rw [min_eq_left h5]
      have : 0 ≤ (2 * blockLin s b (recEval (g i) ω) ^ 2 + 2 * Cc ^ 2) / K := by positivity
      linarith
    · rw [min_eq_right h5]
      have : Z (recEval (g i) ω) ≤ (2 * blockLin s b (recEval (g i) ω) ^ 2 + 2 * Cc ^ 2) / K := by
        rw [le_div_iff₀ hK]; nlinarith
      linarith
  refine (integral_mono (fZ.integrable _) ((f1.add (f3.div_const K)).integrable _) pt).trans ?_
  rw [integral_add (f1.integrable _) ((f3.div_const K).integrable _), integral_div,
    integral_add (f2.integrable _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  have h6 : (2 * ∫ ω, blockLin s b (recEval (g i) ω) ^ 2 ∂fairLaw (m i) (n i) (νs i) + 2 * Cc ^ 2) / K ≤
      (2 * C + 2 * Cc ^ 2) / K := by gcongr
  linarith

end Blocks

theorem abs_min_sub_min_le (a b c d : ℝ) : |min a b - min c d| ≤ |a - c| + |b - d| :=
  (abs_min_sub_min_le_max a b c d).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

theorem mul_le_one_of_le' {a x : ℝ} (ha : a ≤ 1) (hx : 0 ≤ x) (hx1 : x ≤ 1) : a * x ≤ 1 :=
  (mul_le_of_le_one_left hx ha).trans hx1

variable {m n : ℕ → ℕ} {R : ℕ → Set ℝ} {νs : ∀ i, Measure (R i)} [∀ i, IsProbabilityMeasure (νs i)]
  {ρ : ℝ} {g : ∀ i, Score → R i → ℝ} {c δ X : ℕ → ℝ}

/-- **Recipes.** Let `0 < α < 1` and `ζ ≥ 0`. Along a tradable magnitude regime, for each
feasible Gaussian test and each `e > 0`, there is a `[0, 1]`-valued cylinder function that
approximates the test in mean under the Gaussian law within `e`, together with level-`α` record
tests that eventually approximate the same cylinder function of the record statistics in mean
under the fair laws within `e`. -/
theorem exists_recipe (S : GaussianPaths.{u}) {α ζ : ℝ} (hα : 0 < α ∧ α < 1) (hζ : 0 ≤ ζ)
    (h : MagRegime atTop m n νs lam ρ g c) (hT : Tradable atTop m n νs g ζ δ X) {f : S.Ω → ℝ}
    (hf : S.IsFeasible α ζ lam f) {e : ℝ} (he : 0 < e) :
    ∃ (Ψ : (Elem lam → ℝ) → ℝ) (Φ : ∀ i, Record (R i) (m i) (n i) → ℝ), IsCyl Ψ ∧
      (∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) ∧ ∫ ω, |Ψ (gaussEval S ρ ω) - f ω| ∂S.P ≤ e ∧
      (∀ i, IsLevelTest α ζ (Φ i)) ∧ ∀ᶠ i in atTop,
        ∫ ω, |Φ i ω - Ψ (recEval (g i) ω)| ∂fairLaw (m i) (n i) (νs i) ≤ e := by
  classical
  obtain ⟨hα0, hα1⟩ := hα
  set η : ℝ := α * e / 16 with hη'
  have hη : 0 < η := by positivity
  have hfac : α / (α + 2 * η) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hfac0 : 0 ≤ α / (α + 2 * η) := by positivity
  have hfac1 : 1 - α / (α + 2 * η) ≤ e / 8 := by
    rw [one_sub_div (by positivity), div_le_iff₀ (by positivity), hη']
    nlinarith [mul_pos he hη]
  -- the hedge
  obtain ⟨w, hg⟩ := exists_hedge hζ hf (by positivity : 0 < (η * min e 1 / 8) ^ 2)
  obtain ⟨f₀, hf₀, hf₀1, hf₀2⟩ := exists_cylinder hf.1 hf.2.1 (by positivity : 0 < e / 8)
  have he1 : 0 < min e 1 := lt_min he one_pos
  -- the cylinder function
  obtain ⟨b₀, -, -, -, -, h5₀, h6₀⟩ := exists_block S hf₀ .price ⟨1, le_rfl, fun _ => rfl⟩
    ⟨1, zero_le_one, le_rfl⟩ ⟨1, zero_le_one, le_rfl⟩ le_rfl rfl (C := 1) fun ω => by
      rw [abs_of_nonneg (hf₀1 ω).1]; exact (hf₀1 ω).2
  set Ψ₀ : (Elem lam → ℝ) → ℝ := fun x => max (b₀.coef x) 0 with hΨ₀
  have hΨ₀c : IsCyl Ψ₀ := b₀.cyl.comp (f := fun x => max x 0) (by fun_prop)
  have hΨ₀1 : ∀ x, 0 ≤ Ψ₀ x ∧ Ψ₀ x ≤ 1 := fun x =>
    ⟨le_max_right _ _, max_le (by have := (abs_le.1 (b₀.coef_le x)).2; rwa [h5₀] at this)
      zero_le_one⟩
  have hΨ₀G : ∀ ω, Ψ₀ (gaussEval S ρ ω) = f₀ ω := fun ω => by
    simp only [hΨ₀, h6₀]; exact max_eq_left (hf₀1 ω).1
  -- the blocks of the hedge
  have hc : ∃ c : Channel lam → ℝ, ∀ i, ∀ j ∈ w.supp, ∀ ω, |w.coeff i j ω| ≤ c j := by
    choose C hC using fun i j => (w.coeff_past i j).exists_bound
    exact ⟨fun j => ∑ i : Fin w.size, |C i j|, fun i j _ ω => ((hC i j ω).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |C i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))⟩
  obtain ⟨c, hc⟩ := hc
  obtain ⟨b, hb⟩ := exists_fieldBlocks w .price hc
  set s := (Finset.univ : Finset (Fin w.size)) ×ˢ w.supp with hs
  have hdis : BlocksDisjoint s b := fieldBlocks_disjoint w fun p hp =>
    ⟨(hb p hp).2.1, (hb p hp).2.2.1, (hb p hp).2.2.2.1⟩
  have hprice : ∀ j ∈ s, (b j).kind = .price := fun p hp => (hb p hp).1
  have hlinG : ∀ ω, blockLin s b (gaussEval S ρ ω) = w.integral .price ω := fun ω =>
    (fieldBlocks_lin w .price ρ (fun p hp => ⟨(hb p hp).1, (hb p hp).2.1, (hb p hp).2.2.1,
      (hb p hp).2.2.2.1, (hb p hp).2.2.2.2.2 ρ⟩) ω).1
  have hcostG : ∀ ω, blockCost s b ζ (gaussEval S ρ ω) = w.cost ζ ω := fun ω => by
    rw [SimpleField.cost, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨-, h2, h3, h4, -, h5⟩ := hb p hp
    rw [Block.mass, h2, h3, h4, h5]
  obtain ⟨Cc, hCc0, hCc⟩ := exists_blockCost_le s b hζ
  -- the shortfall of the hedge
  set E : S.Ω → ℝ := fun ω => max (f ω - α - (w.integral .price ω - w.cost ζ ω)) 0 with hE
  have hEm : MemLp E 2 S.P := by
    have h1 : MemLp (fun ω => blockLin s b (gaussEval S ρ ω)) 2 S.P := memLp_blockLin s b S ρ
    have h2 : MemLp (fun ω => blockCost s b ζ (gaussEval S ρ ω)) 2 S.P :=
      MemLp.of_bound (measurable_cyl S ρ (isCyl_blockCost s b ζ)).aestronglyMeasurable Cc
        (ae_of_all _ fun ω => hCc _)
    have h3 : MemLp f 2 S.P := MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.2.1 ω).1]; exact (hf.2.1 ω).2)
    simp only [hlinG] at h1
    simp only [hcostG] at h2
    exact ((h3.sub (memLp_const α)).sub (h1.sub h2)).pos_part
  have hE1 : ∫ ω, E ω ∂S.P ≤ η * min e 1 / 8 := by
    have h1 := integral_abs_le_sqrt hEm
    have h2 : ∫ ω, |E ω| ∂S.P = ∫ ω, E ω ∂S.P :=
      integral_congr_ae (ae_of_all _ fun ω => abs_of_nonneg (le_max_right _ _))
    rw [h2] at h1
    refine h1.trans ((Real.sqrt_le_sqrt hg).trans (le_of_eq (Real.sqrt_sq (by positivity))))
  -- the bound of one gain
  set good : ℕ → Prop := fun i => 0 < secondMoment (νs i) ∧ ∀ (ω : Record (R i) (m i) (n i)) t,
    |gain s b (g i) (secondMoment (νs i)) ζ (δ i) ω t| ≤ η with hgood
  have hgev : ∀ᶠ i in atTop, good i := by
    have hlim := hT.small.const_mul (blockBound s b)
    rw [mul_zero] at hlim
    filter_upwards [hT.moment_pos, hT.gate_nonneg, hT.bound, hlim.eventually_lt_const hη] with
      i h1 h2 h3 h4
    exact ⟨h1, fun ω t => (abs_gain_le s b h2 h1 h3.1 h3.2
      (div_nonneg hζ (Real.sqrt_nonneg _)) ω t).trans h4.le⟩
  -- the tests
  set Λ : (Elem lam → ℝ) → ℝ := fun x => blockLin s b x - blockCost s b ζ x with hΛ
  have hΛc : IsCyl Λ := (isCyl_blockLin s b).sub (isCyl_blockCost s b ζ)
  refine ⟨fun x => α / (α + 2 * η) * min (Ψ₀ x) (max (α + 2 * η + Λ x) 0),
    fun i ω => if good i then α / (α + 2 * η) * min (Ψ₀ (recEval (g i) ω))
      (capital s b (g i) (secondMoment (νs i)) α ζ (δ i) η ω (n i)) else 0,
    ?_, fun x => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact hΨ₀c.comp₂ hΛc (f := fun x y => α / (α + 2 * η) * min x (max (α + 2 * η + y) 0))
      (by fun_prop)
  · exact mul_nonneg hfac0 (le_min (hΨ₀1 x).1 (le_max_right _ _))
  · exact mul_le_one_of_le' hfac (le_min (hΨ₀1 x).1 (le_max_right _ _))
      ((min_le_left _ _).trans (hΨ₀1 x).2)
  · -- the Gaussian error
    have pt : ∀ ω, |α / (α + 2 * η) * min (Ψ₀ (gaussEval S ρ ω))
        (max (α + 2 * η + Λ (gaussEval S ρ ω)) 0) - f ω| ≤ e / 8 + (|f₀ ω - f ω| + E ω) := fun ω => by
      rw [hΨ₀G]
      set P := max (α + 2 * η + Λ (gaussEval S ρ ω)) 0 with hP
      have hP0 : 0 ≤ P := le_max_right _ _
      have hPE : f ω - P ≤ E ω := by
        have h1 : α + 2 * η + Λ (gaussEval S ρ ω) ≤ P := le_max_left _ _
        have h2 : f ω - α - (w.integral .price ω - w.cost ζ ω) ≤ E ω := le_max_left _ _
        simp only [hΛ, hlinG, hcostG] at h1
        linarith
      have hE0 : 0 ≤ E ω := le_max_right _ _
      have hmin0 : 0 ≤ min (f₀ ω) P := le_min (hf₀1 ω).1 hP0
      have hmin1 : min (f₀ ω) P ≤ 1 := (min_le_left _ _).trans (hf₀1 ω).2
      have h3 : |α / (α + 2 * η) * min (f₀ ω) P - min (f₀ ω) P| ≤ e / 8 := by
        rw [← sub_one_mul, abs_mul, abs_sub_comm, abs_of_nonneg (by linarith), abs_of_nonneg hmin0]
        exact (mul_le_of_le_one_right (by linarith) hmin1).trans hfac1
      have h4 : |min (f₀ ω) P - min (f ω) P| ≤ |f₀ ω - f ω| := by
        have := abs_min_sub_min_le (f₀ ω) P (f ω) P
        simpa using this
      have h5 : |min (f ω) P - f ω| ≤ E ω := by
        rcases le_total (f ω) P with h | h
        · rw [min_eq_left h, sub_self, abs_zero]; exact hE0
        · rw [min_eq_right h, abs_sub_comm, abs_of_nonneg (by linarith)]; exact hPE
      calc _ ≤ _ := abs_sub_le _ (min (f₀ ω) P) _
        _ ≤ _ := add_le_add h3 ((abs_sub_le _ (min (f ω) P) _).trans (add_le_add h4 h5))
    have hi1 : Integrable (fun ω => |f₀ ω - f ω|) S.P := by
      refine (Integrable.of_bound (C := 2) ((Measurable.mono (hf₀.measurable le_rfl)
        (pathSigma_le S lam) le_rfl).aestronglyMeasurable.sub hf.aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)).abs
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> simp only [Pi.sub_apply] <;>
        linarith [(hf₀1 ω).1, (hf₀1 ω).2, (hf.2.1 ω).1, (hf.2.1 ω).2]
    have hi2 : Integrable E S.P := hEm.integrable one_le_two
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
      ((integrable_const (e / 8)).add (hi1.add hi2)) (ae_of_all _ pt)).trans ?_
    refine (integral_add (integrable_const _) (hi1.add hi2)).le.trans ?_
    refine (add_le_add_right (integral_add hi1 hi2).le _).trans ?_
    rw [integral_const, probReal_univ, one_smul]
    have : η * min e 1 / 8 ≤ e / 8 := by
      have h1 : min e 1 ≤ 1 := min_le_right _ _
      have h2 : η ≤ e := by rw [hη']; nlinarith
      nlinarith
    linarith
  · intro i
    by_cases hκ : good i
    · simp only [hκ, ite_true]
      obtain ⟨hv, hgain⟩ := hκ
      have fC := fine_capital (α := α) s b (h.fine i) hgain (n i)
      have f0 : Fine fun ω : Record (R i) (m i) (n i) => Ψ₀ (recEval (g i) ω) :=
        hΨ₀c.fine (h.fine i) measurable_id
      have f1 := (Fine.const (α / (α + 2 * η))).mul (f0.min fC)
      refine ⟨⟨f1.1, fun ω => ?_⟩, fun Q hQ => ?_⟩
      · have hcap := capital_nonneg s b hα0.le hη.le hgain ω (n i)
        exact ⟨mul_nonneg hfac0 (le_min (hΨ₀1 _).1 hcap), mul_le_one_of_le' hfac
          (le_min (hΨ₀1 _).1 hcap) ((min_le_left _ _).trans (hΨ₀1 _).2)⟩
      · have := hQ.1
        calc _ ≤ ∫ ω, α / (α + 2 * η) *
                capital s b (g i) (secondMoment (νs i)) α ζ (δ i) η ω (n i) ∂Q :=
              integral_mono (f1.integrable _) (((Fine.const _).mul fC).integrable _) fun ω =>
                mul_le_mul_of_nonneg_left (min_le_right _ _) hfac0
          _ ≤ α / (α + 2 * η) * (α + 2 * η) := by
              rw [integral_const_mul]
              exact mul_le_mul_of_nonneg_left
                (integral_capital_le s b hζ hv (h.fine i) hgain hQ (n i)) hfac0
          _ = α := div_mul_cancel₀ _ (by positivity)
    · simp only [hκ, ite_false]
      exact ⟨⟨measurable_const, fun ω => ⟨le_rfl, zero_le_one⟩⟩, fun Q hQ => by simpa using hα0.le⟩
  · -- the error on the record
    have hsm : Small atTop m n νs fun i ω => (∑ t ∈ Finset.range (n i),
        gain s b (g i) (secondMoment (νs i)) ζ (δ i) ω t) - Λ (recEval (g i) ω) :=
      h.small_gain s b hT hζ hdis hprice
    set q : ℝ := η * min e 1 / 8 with hq'
    have hq : 0 < q := by positivity
    have hloss := h.eventually_loss_le s b S hα0.le hζ (L := q) hq (by
      refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun ω => le_max_right _ _)
        (hEm.integrable one_le_two) (ae_of_all _ fun ω => ?_)) hE1
      show max _ _ ≤ max _ _
      rw [hlinG, hcostG]
      exact max_le_max (by linarith [(hf.2.1 ω).1]) le_rfl)
    filter_upwards [hgev, hloss, hsm.lim.eventually_lt_const hq, hT.fine] with i hκ h1 h2 fr
    simp only [hκ, ite_true]
    obtain ⟨hv, hgain⟩ := hκ
    set I : Record (R i) (m i) (n i) → ℝ := fun ω =>
      if η ≤ capital s b (g i) (secondMoment (νs i)) α ζ (δ i) η ω (n i) then 0 else 1 with hI
    set D : Record (R i) (m i) (n i) → ℝ := fun ω =>
      ∑ t ∈ Finset.range (n i), gain s b (g i) (secondMoment (νs i)) ζ (δ i) ω t with hD
    have fI : Fine I := Fine.ite_le (Fine.const η) (fine_capital s b (h.fine i) hgain (n i))
      (Fine.const 0) (Fine.const 1)
    have fD : Fine D := Fine.sum _ fun t _ => fine_gain s b (h.fine i) hgain t
    have fL : Fine fun ω : Record (R i) (m i) (n i) => Λ (recEval (g i) ω) :=
      hΛc.fine (h.fine i) measurable_id
    have fE : Fine fun ω => |D ω - Λ (recEval (g i) ω)| := (fD.sub fL).abs
    have fC := fine_capital (α := α) s b (h.fine i) hgain (n i)
    have f0 : Fine fun ω : Record (R i) (m i) (n i) => Ψ₀ (recEval (g i) ω) :=
      hΨ₀c.fine (h.fine i) measurable_id
    have hstop : η * ∫ ω, I ω ∂fairLaw (m i) (n i) (νs i) ≤ 3 * q := by
      refine (stop_le s b hζ hv (h.fine i) hgain
        ((isMartingaleLaw_fair (νs i) ((fr.pow 2).integrable _)).isNullLaw hζ)).trans ?_
      have pt : ∀ ω, max (-(α + D ω)) 0 ≤ max (-(α + Λ (recEval (g i) ω))) 0 +
          |D ω - Λ (recEval (g i) ω)| := fun ω => by
        have := abs_max_sub_max_le_abs' (-(α + D ω)) (-(α + Λ (recEval (g i) ω)))
        have h3 := (le_abs_self _).trans this
        rw [show -(α + D ω) - -(α + Λ (recEval (g i) ω)) = -(D ω - Λ (recEval (g i) ω)) by ring,
          abs_neg] at h3
        linarith
      have f2 : Fine fun ω => max (-(α + D ω)) 0 := ((Fine.const _).add fD).neg.max (Fine.const 0)
      have f3 : Fine fun ω : Record (R i) (m i) (n i) => max (-(α + Λ (recEval (g i) ω))) 0 :=
        ((Fine.const _).add fL).neg.max (Fine.const 0)
      refine (integral_mono (f2.integrable _) ((f3.add fE).integrable _) pt).trans ?_
      rw [integral_add (f3.integrable _) (fE.integrable _)]
      have h1' : ∫ ω, max (-(α + Λ (recEval (g i) ω))) 0 ∂fairLaw (m i) (n i) (νs i) ≤ q + q := h1
      have h2' : ∫ ω, |D ω - Λ (recEval (g i) ω)| ∂fairLaw (m i) (n i) (νs i) < q := h2
      linarith
    have hstop' : ∫ ω, I ω ∂fairLaw (m i) (n i) (νs i) ≤ 3 * e / 8 := by
      have h3 : q ≤ η * (e / 8) := by
        rw [hq', mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith [min_le_left e 1]) hη.le
      have h4 : η * ∫ ω, I ω ∂fairLaw (m i) (n i) (νs i) ≤ η * (3 * e / 8) := by linarith
      exact le_of_mul_le_mul_left h4 hη
    have pt : ∀ ω, |α / (α + 2 * η) * min (Ψ₀ (recEval (g i) ω))
        (capital s b (g i) (secondMoment (νs i)) α ζ (δ i) η ω (n i)) - α / (α + 2 * η) *
          min (Ψ₀ (recEval (g i) ω)) (max (α + 2 * η + Λ (recEval (g i) ω)) 0)| ≤
        I ω + |D ω - Λ (recEval (g i) ω)| := fun ω => by
      have hcap := capital_nonneg s b hα0.le hη.le hgain ω (n i)
      rw [← mul_sub, abs_mul, abs_of_nonneg hfac0]
      refine (mul_le_of_le_one_left (abs_nonneg _) hfac).trans ?_
      by_cases hst : η ≤ capital s b (g i) (secondMoment (νs i)) α ζ (δ i) η ω (n i)
      · have h3 := capital_eq s b ω hst
        have h4 : capital s b (g i) (secondMoment (νs i)) α ζ (δ i) η ω (n i) = max (α + 2 * η + D ω) 0 := by
          rw [max_eq_left (by rw [hD, ← h3]; exact hcap)]; exact h3
        have h5 := abs_min_sub_min_le (Ψ₀ (recEval (g i) ω)) (max (α + 2 * η + D ω) 0)
          (Ψ₀ (recEval (g i) ω)) (max (α + 2 * η + Λ (recEval (g i) ω)) 0)
        have h6 := abs_max_sub_max_le_abs' (α + 2 * η + D ω) (α + 2 * η + Λ (recEval (g i) ω))
        rw [sub_self, abs_zero, zero_add] at h5
        rw [add_sub_add_left_eq_sub] at h6
        rw [h4]
        simp only [hI, hst, ite_true, zero_add]
        exact h5.trans h6
      · have a1 : 0 ≤ min (Ψ₀ (recEval (g i) ω)) (capital s b (g i) (secondMoment (νs i)) α ζ (δ i) η ω (n i)) :=
          le_min (hΨ₀1 _).1 hcap
        have a2 : min (Ψ₀ (recEval (g i) ω)) (capital s b (g i) (secondMoment (νs i)) α ζ (δ i) η ω (n i)) ≤ 1 :=
          (min_le_left _ _).trans (hΨ₀1 _).2
        have a3 : 0 ≤ min (Ψ₀ (recEval (g i) ω)) (max (α + 2 * η + Λ (recEval (g i) ω)) 0) :=
          le_min (hΨ₀1 _).1 (le_max_right _ _)
        have a4 : min (Ψ₀ (recEval (g i) ω)) (max (α + 2 * η + Λ (recEval (g i) ω)) 0) ≤ 1 :=
          (min_le_left _ _).trans (hΨ₀1 _).2
        simp only [hI, hst, ite_false]
        refine le_add_of_le_of_nonneg (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
    have f4 := ((((Fine.const (α / (α + 2 * η))).mul (f0.min fC))).sub
      ((Fine.const (α / (α + 2 * η))).mul
        (f0.min (((Fine.const (α + 2 * η)).add fL).max (Fine.const 0))))).abs
    refine (integral_mono (f4.integrable _) ((fI.add fE).integrable _) pt).trans ?_
    rw [integral_add (fI.integrable _) (fE.integrable _)]
    have h2' : ∫ ω, |D ω - Λ (recEval (g i) ω)| ∂fairLaw (m i) (n i) (νs i) < q := h2
    have h3 : q ≤ e / 8 := by
      have h1 : min e 1 ≤ 1 := min_le_right _ _
      have h2 : η ≤ e := by rw [hη']; nlinarith
      rw [hq']; nlinarith
    linarith

/-- **Each Gaussian power curve is approached by tests on the record.** Let `0 < α < 1` and `ζ ≥ 0`.
Along a tradable regime, for each Gaussian power curve, each `T` and each `e > 0` there are level-`α`
tests whose power at each `τ ≤ T` is eventually within `e` of the curve. -/
theorem exists_tests (S : GaussianPaths.{u}) {α ζ : ℝ} (hα : 0 < α ∧ α < 1) (hζ : 0 ≤ ζ)
    (h : MagRegime atTop m n νs lam ρ g c) (hT : Tradable atTop m n νs g ζ δ X) {p : C(ℝ≥0, ℝ)}
    (hp : p ∈ S.region α ζ lam ρ) (T : ℝ≥0) {e : ℝ} (he : 0 < e) :
    ∃ Φ : ∀ i, Record (R i) (m i) (n i) → ℝ, (∀ i, IsLevelTest α ζ (Φ i)) ∧
      ∀ τ ≤ T, ∀ᶠ i in atTop, |power (νs i) (Φ i) τ - p τ| ≤ e := by
  obtain ⟨f, hf, hpf⟩ := hp
  set A : ℝ := Real.exp ((T : ℝ) * T) with hA
  have hA0 : 0 < A := Real.exp_pos _
  set K : ℝ := 8 * A / e with hK'
  have hK : 0 < K := by positivity
  obtain ⟨Ψ, Φ, h1, h2, h3, h4, h6⟩ := exists_recipe S hα hζ h hT hf
    (by positivity : 0 < e / (8 * K))
  have h01 : ∀ i ω, |Φ i ω| ≤ 1 := fun i ω => by
    have := (h4 i).1.2 ω
    rw [abs_of_nonneg this.1]; exact this.2
  have fΦ : ∀ i, Fine (Φ i) := fun i => ⟨(h4 i).1.1, 1, h01 i⟩
  refine ⟨Φ, h4, fun τ hτ => ?_⟩
  have hF := h.follows_alternative S (tendsto_const_nhds (x := τ))
  have hM : ∫ ω, Real.exp ((τ : ℝ) * gaussEval (lam := lam) S ρ ω none - (τ : ℝ) ^ 2 / 2) ^ 2 ∂S.P ≤
      A := by
    have : ∫ ω, Real.exp ((τ : ℝ) * gaussEval (lam := lam) S ρ ω none - (τ : ℝ) ^ 2 / 2) ^ 2 ∂S.P =
        Real.exp (τ * τ) := by
      rw [← integral_altDensity_mul (S := S) (lam := lam) h.rho_mem' τ τ]
      exact integral_congr_ae (ae_of_all _ fun ω => pow_two _)
    rw [this]
    exact Real.exp_le_exp.2 (mul_le_mul hτ hτ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
  have := eventually_power_close h le_rfl hF (φ := Φ) h01 h1
    (fun x => by rw [abs_of_nonneg (h2 x).1]; exact (h2 x).2) (Eventually.of_forall fΦ)
    hf.aestronglyMeasurable
    (fun ω => by rw [abs_of_nonneg (hf.2.1 ω).1]; exact (hf.2.1 ω).2) hK
    (by positivity : 0 < e / 4) h6 h3
  filter_upwards [this] with i hi
  rw [power_eq_mixLik _ (fΦ i), hpf]
  refine hi.trans ?_
  have a1 : (∫ ω, Real.exp ((τ : ℝ) * gaussEval (lam := lam) S ρ ω none - (τ : ℝ) ^ 2 / 2) ^ 2
      ∂S.P) / K ≤ e / 8 := by
    rw [div_le_iff₀ hK, hK']
    refine hM.trans (le_of_eq ?_)
    field_simp
  have a2 : K * (e / (8 * K) + e / (8 * K)) = e / 4 := by field_simp; norm_num
  linarith

end ConditionalDriftTestPower
