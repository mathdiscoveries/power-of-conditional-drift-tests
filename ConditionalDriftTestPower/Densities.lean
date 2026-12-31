/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Joint

/-!
# Limits of means under the likelihoods
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {lam : ℝ≥0∞}

variable {l : Filter ℕ} {m n : ℕ → ℕ} {R : ℕ → Set ℝ} {νs : ∀ i, Measure (R i)}
  [∀ i, IsProbabilityMeasure (νs i)] {ρ : ℝ} {g : ∀ i, Score → R i → ℝ} {ct : ℕ → ℝ}

theorem MagRegime.tendsto_cyl (h : MagRegime atTop m n νs lam ρ g ct) (hl : l ≤ atTop)
    (S : GaussianPaths.{u}) {Φ : (Elem lam → ℝ) → ℝ} (hΦ : IsCyl Φ) {C : ℝ}
    (hb : ∀ x, |Φ x| ≤ C) :
    Tendsto (fun i => ∫ ω, Φ (recEval (g i) ω) ∂fairLaw (m i) (n i) (νs i)) l
      (𝓝 (∫ ω, Φ (gaussEval S ρ ω) ∂S.P)) := (h.tendsto_cyl_seq S hΦ hb).mono_left hl

/-- The record likelihoods `ψ_i` follow the Gaussian likelihood `exp b`, where `b` is a continuous
function of finitely many statistics and `exp b` is square integrable with mean one under the
Gaussian law. Eventually along `l`, each `ψ_i` is measurable and bounded, has mean one under the
fair record law and equals `exp A_i`. The difference `A_i - b ∘ recEval (g i)` is eventually
measurable and bounded, and its mean absolute value under the fair record law tends to zero. -/
structure Follows (l : Filter ℕ) (m n : ℕ → ℕ) {R : ℕ → Set ℝ} (νs : ∀ i, Measure (R i))
    (g : ∀ i, Score → R i → ℝ) (S : GaussianPaths.{u}) (ρ : ℝ)
    (ψ : ∀ i, Record (R i) (m i) (n i) → ℝ) (b : (Elem lam → ℝ) → ℝ) : Prop where
  cyl : IsCyl b
  memLp : MemLp (fun ω => Real.exp (b (gaussEval S ρ ω))) 2 S.P
  gauss_one : ∫ ω, Real.exp (b (gaussEval S ρ ω)) ∂S.P = 1
  fine : ∀ᶠ i in l, Fine (ψ i)
  record_one : ∀ᶠ i in l, ∫ ω, ψ i ω ∂fairLaw (m i) (n i) (νs i) = 1
  log : ∃ A : ∀ i, Record (R i) (m i) (n i) → ℝ, (∀ᶠ i in l, ∀ ω, ψ i ω = Real.exp (A i ω)) ∧
    Small l m n νs fun i ω => A i ω - b (recEval (g i) ω)

theorem min_exp_sub_exp_le {K : ℝ} (hK : 0 < K) (a b : ℝ) :
    max (min (Real.exp b) K - Real.exp a) 0 ≤ K * |a - b| := by
  refine max_le ?_ (by positivity)
  have h1 := Real.add_one_le_exp (a - b)
  have h2 : Real.exp a = Real.exp b * Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
  have h3 : min (Real.exp b) K ≤ Real.exp b := min_le_left _ _
  have h4 : min (Real.exp b) K ≤ K := min_le_right _ _
  have h5 : 0 < min (Real.exp b) K := lt_min (Real.exp_pos _) hK
  have h6 : min (Real.exp b) K * Real.exp (a - b) ≤ Real.exp a := by
    rw [h2]; exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have h7 : -(a - b) ≤ |a - b| := neg_le_abs _
  calc _ ≤ min (Real.exp b) K * (1 - Real.exp (a - b)) := by linarith
    _ ≤ min (Real.exp b) K * |a - b| := by gcongr; linarith
    _ ≤ _ := by gcongr

variable {S : GaussianPaths.{u}} {ψ : ∀ i, Record (R i) (m i) (n i) → ℝ} {b : (Elem lam → ℝ) → ℝ}

theorem integrable_cyl (S : GaussianPaths.{u}) (ρ : ℝ) {Φ : (Elem lam → ℝ) → ℝ}
    (hΦ : IsCyl Φ) {C : ℝ} (hb : ∀ x, |Φ x| ≤ C) :
    Integrable (fun ω => Φ (gaussEval S ρ ω)) S.P :=
  Integrable.of_bound (measurable_cyl S ρ hΦ).aestronglyMeasurable C (ae_of_all _ fun _ => hb _)

theorem abs_min_exp_le {K : ℝ} (hK : 0 < K) (x : ℝ) : |min (Real.exp x) K| ≤ K := by
  rw [abs_of_nonneg (lt_min (Real.exp_pos _) hK).le]; exact min_le_right _ _

omit [∀ i, IsProbabilityMeasure (νs i)] in
/-- The part of the Gaussian likelihood above the height `K`. -/
theorem Follows.gauss_tail (h : Follows l m n νs g S ρ ψ b) {K : ℝ} (hK : 0 < K) :
    ∫ ω, |Real.exp (b (gaussEval S ρ ω)) - min (Real.exp (b (gaussEval S ρ ω))) K| ∂S.P ≤
      (∫ ω, Real.exp (b (gaussEval S ρ ω)) ^ 2 ∂S.P) / K := by
  have hc := integrable_cyl S ρ (h.cyl.comp (f := fun x => min (Real.exp x) K) (by fun_prop))
    (fun x => abs_min_exp_le hK _)
  rw [← integral_div]
  refine integral_mono ((h.memLp.integrable one_le_two).sub hc).abs (h.memLp.integrable_sq.div_const K)
    fun ω => ?_
  show |_ - _| ≤ _ / K
  rcases le_total (Real.exp (b (gaussEval S ρ ω))) K with h1 | h1
  · rw [min_eq_left h1, sub_self, abs_zero]; positivity
  · rw [min_eq_right h1, abs_of_nonneg (by linarith), le_div_iff₀ hK]
    nlinarith

omit [∀ i, IsProbabilityMeasure (νs i)] in
theorem Follows.gauss_min (h : Follows l m n νs g S ρ ψ b) {K : ℝ} (hK : 0 < K) :
    1 - (∫ ω, Real.exp (b (gaussEval S ρ ω)) ^ 2 ∂S.P) / K ≤
      ∫ ω, min (Real.exp (b (gaussEval S ρ ω))) K ∂S.P := by
  have hc := integrable_cyl S ρ (h.cyl.comp (f := fun x => min (Real.exp x) K) (by fun_prop))
    (fun x => abs_min_exp_le hK _)
  have h1 := h.gauss_tail hK
  have h2 : ∫ ω, Real.exp (b (gaussEval S ρ ω)) ∂S.P -
      ∫ ω, min (Real.exp (b (gaussEval S ρ ω))) K ∂S.P ≤
        (∫ ω, Real.exp (b (gaussEval S ρ ω)) ^ 2 ∂S.P) / K := by
    rw [← integral_sub (h.memLp.integrable one_le_two) hc]
    exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans h1)
  rw [h.gauss_one] at h2
  linarith

/-- **The likelihoods on the record are close in mean to bounded functions of the statistics.** -/
theorem Follows.approx (hreg : MagRegime atTop m n νs lam ρ g ct) (hl : l ≤ atTop)
    (h : Follows l m n νs g S ρ ψ b) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ i in l, ∫ ω, |ψ i ω - min (Real.exp (b (recEval (g i) ω))) K|
      ∂fairLaw (m i) (n i) (νs i) ≤
        (∫ ω, Real.exp (b (gaussEval S ρ ω)) ^ 2 ∂S.P) / K + ε := by
  obtain ⟨A, hA, hs⟩ := h.log
  have hlim := hreg.tendsto_cyl hl S
    (h.cyl.comp (f := fun x => min (Real.exp x) K) (by fun_prop)) (fun x => abs_min_exp_le hK _)
  have fb := h.cyl
  have hs' : Tendsto (fun i => 2 * (K * ∫ ω, |A i ω - b (recEval (g i) ω)|
      ∂fairLaw (m i) (n i) (νs i))) l (𝓝 0) := by
    simpa using (Tendsto.const_mul K hs.lim).const_mul 2
  have hg := h.gauss_min hK
  filter_upwards [h.record_one, hA, hlim.eventually_const_lt
    (sub_lt_self _ (half_pos hε)), hs'.eventually_lt_const (half_pos hε), h.fine, hs.fine]
    with i h1 h2 h3 h4 f1 f2
  have fg := hreg.fine i
  have pt : ∀ ω, |ψ i ω - min (Real.exp (b (recEval (g i) ω))) K| ≤
      (ψ i ω - min (Real.exp (b (recEval (g i) ω))) K) +
        2 * (K * |A i ω - b (recEval (g i) ω)|) := fun ω => by
    have := min_exp_sub_exp_le hK (A i ω) (b (recEval (g i) ω))
    rw [← h2 ω] at this
    have h5 := (le_max_left _ _).trans this
    have h6 := (le_max_right _ _).trans this
    rcases le_total 0 (ψ i ω - min (Real.exp (b (recEval (g i) ω))) K) with h7 | h7
    · rw [abs_of_nonneg h7]; linarith
    · rw [abs_of_nonpos h7]; linarith
  refine (integral_mono of_shape of_shape pt).trans ?_
  rw [integral_add, integral_sub, h1, integral_const_mul, integral_const_mul] <;> try exact of_shape
  linarith

theorem abs_max_sub_max_le_abs' (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  simpa using abs_max_sub_max_le_max a 0 b 0

/-- **Upper limit of the best gain.** Positive parts of combinations of likelihoods on the record
have means at most about those in the Gaussian model. -/
theorem eventually_combo_le (hreg : MagRegime atTop m n νs lam ρ g ct) (hl : l ≤ atTop) {J : Type*} (s : Finset J)
    (a : J → ℝ) {ψ : J → ∀ i, Record (R i) (m i) (n i) → ℝ} {b : J → (Elem lam → ℝ) → ℝ}
    (h : ∀ j ∈ s, Follows l m n νs g S ρ (ψ j) (b j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∫ ω, max (∑ j ∈ s, a j * ψ j i ω) 0 ∂fairLaw (m i) (n i) (νs i) ≤
      ∫ ω, max (∑ j ∈ s, a j * Real.exp (b j (gaussEval S ρ ω))) 0 ∂S.P + ε := by
  set M : ℝ := ∑ j ∈ s, |a j| * ∫ ω, Real.exp (b j (gaussEval S ρ ω)) ^ 2 ∂S.P with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => by positivity
  set K : ℝ := 4 * (M + 1) / ε with hK'
  have hK : 0 < K := by positivity
  have hMK : M / K ≤ ε / 4 := by
    rw [div_le_iff₀ hK, hK']; field_simp; linarith
  set N : ℝ := ∑ j ∈ s, |a j| with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ => abs_nonneg _
  set δ : ℝ := ε / (4 * (N + 1)) with hδ'
  have hδ : 0 < δ := by positivity
  have hNδ : N * δ ≤ ε / 4 := by
    rw [hδ', mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set Φ : (Elem lam → ℝ) → ℝ := fun x => max (∑ j ∈ s, a j * min (Real.exp (b j x)) K) 0 with hΦ
  have hΦc : IsCyl Φ := by
    refine IsCyl.comp (IsCyl.sum s fun j hj => ?_) (f := fun x => max x 0) (by fun_prop)
    exact (h j hj).cyl.comp (f := fun x => a j * min (Real.exp x) K) (by fun_prop)
  have hΦb : ∀ x, |Φ x| ≤ N * K := fun x => by
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    rw [hN, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_min_exp_le hK _) (abs_nonneg _)
  have hlim := hreg.tendsto_cyl hl S hΦc hΦb
  have hall : ∀ᶠ i in l, ∀ j ∈ s, ∫ ω, |ψ j i ω - min (Real.exp (b j (recEval (g i) ω))) K|
      ∂fairLaw (m i) (n i) (νs i) ≤
        (∫ ω, Real.exp (b j (gaussEval S ρ ω)) ^ 2 ∂S.P) / K + δ :=
    (Finset.eventually_all s).2 fun j hj => (h j hj).approx hreg hl hK hδ
  have hgauss : ∫ ω, Φ (gaussEval S ρ ω) ∂S.P ≤
      ∫ ω, max (∑ j ∈ s, a j * Real.exp (b j (gaussEval S ρ ω))) 0 ∂S.P + ε / 4 := by
    have hi1 : ∀ j ∈ s, Integrable (fun ω => a j * Real.exp (b j (gaussEval S ρ ω))) S.P :=
      fun j hj => ((h j hj).memLp.integrable one_le_two).const_mul _
    have hi2 : ∀ j ∈ s, Integrable (fun ω => |a j| * |Real.exp (b j (gaussEval S ρ ω)) -
        min (Real.exp (b j (gaussEval S ρ ω))) K|) S.P := fun j hj =>
      (((h j hj).memLp.integrable one_le_two).sub (integrable_cyl S ρ
        ((h j hj).cyl.comp (f := fun x => min (Real.exp x) K) (by fun_prop))
        (fun x => abs_min_exp_le hK _))).abs.const_mul _
    have pt : ∀ ω, Φ (gaussEval S ρ ω) ≤
        max (∑ j ∈ s, a j * Real.exp (b j (gaussEval S ρ ω))) 0 +
          ∑ j ∈ s, |a j| * |Real.exp (b j (gaussEval S ρ ω)) -
            min (Real.exp (b j (gaussEval S ρ ω))) K| := fun ω => by
      have h1 := abs_max_sub_max_le_abs' (∑ j ∈ s, a j * min (Real.exp (b j (gaussEval S ρ ω))) K)
        (∑ j ∈ s, a j * Real.exp (b j (gaussEval S ρ ω)))
      rw [← Finset.sum_sub_distrib] at h1
      have h2 : |∑ j ∈ s, (a j * min (Real.exp (b j (gaussEval S ρ ω))) K -
          a j * Real.exp (b j (gaussEval S ρ ω)))| ≤ ∑ j ∈ s, |a j| *
          |Real.exp (b j (gaussEval S ρ ω)) - min (Real.exp (b j (gaussEval S ρ ω))) K| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        rw [← mul_sub, abs_mul, abs_sub_comm]
      have h3 := (le_abs_self _).trans (h1.trans h2)
      simp only [hΦ]; linarith
    refine (integral_mono (integrable_cyl S ρ hΦc hΦb) (((integrable_finsetSum s hi1).pos_part).add
      (integrable_finsetSum s hi2)) pt).trans ?_
    refine (integral_add (integrable_finsetSum s hi1).pos_part
      (integrable_finsetSum s hi2)).le.trans ?_
    rw [integral_finsetSum s hi2]
    have : ∑ j ∈ s, ∫ ω, |a j| * |Real.exp (b j (gaussEval S ρ ω)) -
        min (Real.exp (b j (gaussEval S ρ ω))) K| ∂S.P ≤ M / K := by
      rw [hM, Finset.sum_div]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [integral_const_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((h j hj).gauss_tail hK) (abs_nonneg _)
    linarith
  have hfine : ∀ᶠ i in l, ∀ j ∈ s, Fine (ψ j i) :=
    (Finset.eventually_all s).2 fun j hj => (h j hj).fine
  filter_upwards [hall, hlim.eventually_lt_const (lt_add_of_pos_right _ (by positivity : 0 < ε / 4)),
    hfine] with i h1 h2 f1
  have fg := hreg.fine i
  have f2 : ∀ j ∈ s, Fine fun ω : Record (R i) (m i) (n i) =>
      |a j| * |ψ j i ω - min (Real.exp (b j (recEval (g i) ω))) K| := fun j hj => by
    have := f1 j hj
    have := (h j hj).cyl
    exact of_shape
  have f3 : Fine fun ω : Record (R i) (m i) (n i) => max (∑ j ∈ s, a j * ψ j i ω) 0 :=
    (Fine.sum s fun j hj => (Fine.const _).mul (f1 j hj)).max (Fine.const 0)
  have pt : ∀ ω, max (∑ j ∈ s, a j * ψ j i ω) 0 ≤ Φ (recEval (g i) ω) +
      ∑ j ∈ s, |a j| * |ψ j i ω - min (Real.exp (b j (recEval (g i) ω))) K| := fun ω => by
    have h1 := abs_max_sub_max_le_abs' (∑ j ∈ s, a j * ψ j i ω)
      (∑ j ∈ s, a j * min (Real.exp (b j (recEval (g i) ω))) K)
    rw [← Finset.sum_sub_distrib] at h1
    have h2 : |∑ j ∈ s, (a j * ψ j i ω - a j * min (Real.exp (b j (recEval (g i) ω))) K)| ≤
        ∑ j ∈ s, |a j| * |ψ j i ω - min (Real.exp (b j (recEval (g i) ω))) K| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [← mul_sub, abs_mul]
    have h3 := (le_abs_self _).trans (h1.trans h2)
    simp only [hΦ]; linarith
  have f4 : Fine fun ω : Record (R i) (m i) (n i) => Φ (recEval (g i) ω) :=
    hΦc.fine fg measurable_id
  refine (integral_mono (f3.integrable _) ((f4.add (Fine.sum s f2)).integrable _) pt).trans ?_
  rw [integral_add (f4.integrable _) ((Fine.sum s f2).integrable _),
    integral_finsetSum _ fun j hj => (f2 j hj).integrable _]
  have h3 : ∑ j ∈ s, ∫ ω, |a j| * |ψ j i ω - min (Real.exp (b j (recEval (g i) ω))) K|
      ∂fairLaw (m i) (n i) (νs i) ≤ M / K + N * δ := by
    rw [hM, hN, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [integral_const_mul, mul_div_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h1 j hj) (abs_nonneg _)
  linarith

/-- **Limits of powers.** If a test on the record is close in mean to a function `Ψ` of the
statistics, which is close in mean to the Gaussian test `f`, the powers are close. -/
theorem eventually_power_close (hreg : MagRegime atTop m n νs lam ρ g ct) (hl : l ≤ atTop)
    (h : Follows l m n νs g S ρ ψ b) {φ : ∀ i, Record (R i) (m i) (n i) → ℝ}
    (hφ : ∀ i ω, |φ i ω| ≤ 1) {Ψ : (Elem lam → ℝ) → ℝ} (hΨ : IsCyl Ψ) (hΨ1 : ∀ x, |Ψ x| ≤ 1)
    (fφ : ∀ᶠ i in l, Fine (φ i)) {f : S.Ω → ℝ} (hf : AEStronglyMeasurable f S.P) (hf1 : ∀ ω, |f ω| ≤ 1) {η η' K ε : ℝ}
    (hK : 0 < K) (hε : 0 < ε)
    (h1 : ∀ᶠ i in l, ∫ ω, |φ i ω - Ψ (recEval (g i) ω)| ∂fairLaw (m i) (n i) (νs i) ≤ η)
    (h2 : ∫ ω, |Ψ (gaussEval S ρ ω) - f ω| ∂S.P ≤ η') :
    ∀ᶠ i in l, |∫ ω, ψ i ω * φ i ω ∂fairLaw (m i) (n i) (νs i) -
      ∫ ω, f ω * Real.exp (b (gaussEval S ρ ω)) ∂S.P| ≤
        2 * ((∫ ω, Real.exp (b (gaussEval S ρ ω)) ^ 2 ∂S.P) / K) + K * (η + η') + ε := by
  set M := ∫ ω, Real.exp (b (gaussEval S ρ ω)) ^ 2 ∂S.P with hM
  have hcK : IsCyl fun x => min (Real.exp (b x)) K :=
    h.cyl.comp (f := fun x => min (Real.exp x) K) (by fun_prop)
  have hlim := hreg.tendsto_cyl hl S (hΨ.mul hcK) (C := 1 * K) fun x => by
    rw [abs_mul]
    exact mul_le_mul (hΨ1 x) (abs_min_exp_le hK _) (abs_nonneg _) zero_le_one
  have hiE : Integrable (fun ω => Real.exp (b (gaussEval S ρ ω))) S.P :=
    h.memLp.integrable one_le_two
  have hiK := integrable_cyl S ρ hcK (fun x => abs_min_exp_le hK _)
  have hif : Integrable (fun ω => f ω * Real.exp (b (gaussEval S ρ ω))) S.P :=
    hiE.bdd_mul hf (ae_of_all _ fun ω => hf1 ω)
  have hiΨ : Integrable (fun ω => Ψ (gaussEval S ρ ω) * min (Real.exp (b (gaussEval S ρ ω))) K)
      S.P := hiK.bdd_mul (measurable_cyl S ρ hΨ).aestronglyMeasurable (ae_of_all _ fun ω => hΨ1 _)
  have hid : Integrable (fun ω => |Ψ (gaussEval S ρ ω) - f ω|) S.P :=
    ((integrable_cyl S ρ hΨ hΨ1).sub (Integrable.of_bound hf 1 (ae_of_all _ fun ω => hf1 ω))).abs
  have hG : |∫ ω, Ψ (gaussEval S ρ ω) * min (Real.exp (b (gaussEval S ρ ω))) K ∂S.P -
      ∫ ω, f ω * Real.exp (b (gaussEval S ρ ω)) ∂S.P| ≤ K * η' + M / K := by
    rw [← integral_sub hiΨ hif]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hiΨ.sub hif).abs
      ((hid.const_mul K).add (hiE.sub hiK).abs) fun ω => ?_).trans ?_)
    · show |Ψ (gaussEval S ρ ω) * min (Real.exp (b (gaussEval S ρ ω))) K -
        f ω * Real.exp (b (gaussEval S ρ ω))| ≤ K * |Ψ (gaussEval S ρ ω) - f ω| +
          |Real.exp (b (gaussEval S ρ ω)) - min (Real.exp (b (gaussEval S ρ ω))) K|
      have e : Ψ (gaussEval S ρ ω) * min (Real.exp (b (gaussEval S ρ ω))) K -
          f ω * Real.exp (b (gaussEval S ρ ω)) =
          min (Real.exp (b (gaussEval S ρ ω))) K * (Ψ (gaussEval S ρ ω) - f ω) +
          f ω * (min (Real.exp (b (gaussEval S ρ ω))) K - Real.exp (b (gaussEval S ρ ω))) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_min_exp_le hK _) (abs_nonneg _)
      · rw [abs_mul, abs_sub_comm (min _ _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hf1 ω)
    · refine (integral_add (hid.const_mul K) (hiE.sub hiK).abs).le.trans ?_
      rw [integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h2 hK.le) (h.gauss_tail hK)
  filter_upwards [h.approx hreg hl hK (half_pos hε), h1,
    (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually_lt_const (half_pos hε), h.fine, fφ]
    with i a1 a2 a3 f1 f2
  have fg := hreg.fine i
  have fb := h.cyl
  have hF : |∫ ω, ψ i ω * φ i ω ∂fairLaw (m i) (n i) (νs i) -
      ∫ ω, Ψ (recEval (g i) ω) * min (Real.exp (b (recEval (g i) ω))) K
        ∂fairLaw (m i) (n i) (νs i)| ≤ (M / K + ε / 2) + K * η := by
    rw [← integral_sub] <;> try exact of_shape
    refine abs_integral_le_integral_abs.trans ((integral_mono
      (g := fun ω => |ψ i ω - min (Real.exp (b (recEval (g i) ω))) K| +
        K * |φ i ω - Ψ (recEval (g i) ω)|) of_shape of_shape fun ω => ?_).trans ?_)
    · have e : ψ i ω * φ i ω - Ψ (recEval (g i) ω) * min (Real.exp (b (recEval (g i) ω))) K =
          φ i ω * (ψ i ω - min (Real.exp (b (recEval (g i) ω))) K) +
          min (Real.exp (b (recEval (g i) ω))) K * (φ i ω - Ψ (recEval (g i) ω)) := by ring
      show |_ - _| ≤ _
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hφ i ω)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_min_exp_le hK _) (abs_nonneg _)
    · rw [integral_add, integral_const_mul] <;> try exact of_shape
      exact add_le_add a1 (mul_le_mul_of_nonneg_left a2 hK.le)
  rw [Real.norm_eq_abs] at a3
  have t1 := abs_sub_le (∫ ω, ψ i ω * φ i ω ∂fairLaw (m i) (n i) (νs i))
    (∫ ω, Ψ (recEval (g i) ω) * min (Real.exp (b (recEval (g i) ω))) K
        ∂fairLaw (m i) (n i) (νs i)) (∫ ω, f ω * Real.exp (b (gaussEval S ρ ω)) ∂S.P)
  have t2 := abs_sub_le (∫ ω, Ψ (recEval (g i) ω) * min (Real.exp (b (recEval (g i) ω))) K
        ∂fairLaw (m i) (n i) (νs i))
    (∫ ω, Ψ (gaussEval S ρ ω) * min (Real.exp (b (gaussEval S ρ ω))) K ∂S.P)
    (∫ ω, f ω * Real.exp (b (gaussEval S ρ ω)) ∂S.P)
  linarith

end ConditionalDriftTestPower
