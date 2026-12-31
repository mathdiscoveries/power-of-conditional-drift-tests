/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.Small
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Logic.Function.DependsOn

/-!
# Joint limits of the statistics
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

universe u

variable {lam : ℝ≥0∞}

/-- A continuous function of finitely many statistics. -/
def IsCyl (Φ : (Elem lam → ℝ) → ℝ) : Prop :=
  Continuous Φ ∧ ∃ F : Finset (Elem lam), DependsOn Φ (F : Set (Elem lam))

theorem inc_sum {R : Set ℝ} {m n : ℕ} {J : Type*} (s : Finset J) (B : J → ℕ → Record R m n → R → ℝ) (t : ℕ)
    (ω : Record R m n) :
    inc (fun t ω r => ∑ j ∈ s, B j t ω r) t ω = ∑ j ∈ s, inc (B j) t ω := by
  unfold inc
  split_ifs
  · rw [Finset.mul_sum]
  · simp

/-- A linear combination of statistics is a sum of increments. -/
theorem sum_mul_recEval {R : Set ℝ} {m n : ℕ} (g : Score → R → ℝ) {J : Type*} (s : Finset J)
    (e : J → Elem lam) (c : J → ℝ) (ω : Record R m n) :
    ∑ j ∈ s, c j * recEval g ω (e j) = ∑ t ∈ Finset.range n,
      inc (fun t ω r => ∑ j ∈ s, c j * (elemCoef ω (e j) t * elemMag g (e j) r)) t ω := by
  simp only [inc_sum, recEval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  unfold inc
  split_ifs
  · ring
  · simp

theorem abs_comb_le {R : Set ℝ} {m n : ℕ} {g : Score → R → ℝ} {J : Type*} (s : Finset J) (e : J → Elem lam)
    (c : J → ℝ) {C K : ℝ} (hK : 0 ≤ K) (hc : ∀ j ∈ s, |c j| ≤ K)
    (hC : ∀ (e : Elem lam) (r : R), |elemMag g e r| ≤ C) (ω : Record R m n) (t : ℕ) (r : R) :
    |∑ j ∈ s, c j * (elemCoef ω (e j) t * elemMag g (e j) r)| ≤
      s.card * (K * C) * |score ω t| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul s _
    (K * C * |score ω t|) fun j hj => ?_).trans (le_of_eq (by rw [nsmul_eq_mul]; ring)))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (e j) r)
  rw [abs_mul, abs_mul]
  calc _ ≤ K * (|score ω t| * C) :=
        mul_le_mul (hc j hj) (mul_le_mul (abs_elemCoef_le ω _ t) (hC _ r) (abs_nonneg _)
          (abs_nonneg _)) (by positivity) hK
    _ = _ := by ring

theorem MagRegime.tendsto_cos_comb {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {R : ι → Set ℝ}
    {νs : ∀ i, Measure (R i)} [∀ i, IsProbabilityMeasure (νs i)] {ρ : ℝ}
    {g : ∀ i, Score → R i → ℝ} {ct : ι → ℝ} (h : MagRegime l m n νs lam ρ g ct) {J : Type*}
    (s : Finset J) (e : J → Elem lam) (c : J → ℝ) (φ : ℝ) :
    Tendsto (fun i => ∫ ω, Real.cos (φ + ∑ j ∈ s, c j * recEval (g i) ω (e j))
      ∂fairLaw (m i) (n i) (νs i)) l
      (𝓝 (Real.cos φ * Real.exp (-((∫ z, (∑ j ∈ s, c j * elemField ρ (e j) z) ^ 2
        ∂chanMeasure lam) / 2)))) := by
  set V := ∫ z, (∑ j ∈ s, c j * elemField ρ (e j) z) ^ 2 ∂chanMeasure lam with hV
  set B : ∀ i, ℕ → Record (R i) (m i) (n i) → R i → ℝ :=
    fun i t ω r => ∑ j ∈ s, c j * (elemCoef ω (e j) t * elemMag (g i) (e j) r) with hB
  have hBp : ∀ i, Predictable (B i) := fun i => by
    have fg := h.fine i
    exact ⟨fun t r => PastDep.sum fun j _ =>
      ((predictable_elem fg (e j)).past t r).comp fun x => c j * x, fun t => by
        simp only [hB]; exact of_shape⟩
  obtain ⟨C, hC1, hC⟩ := h.exists_bound
  have hK : ∀ j ∈ s, |c j| ≤ ∑ j ∈ s, |c j| := fun j hj =>
    Finset.single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _) hj
  have h4 : Tendsto (fun i => fourth (νs i) (B i)) l (𝓝 0) :=
    h.tendsto_fourth_inc hBp (K := s.card * ((∑ j ∈ s, |c j|) * C)) (hC.mono fun i hi t ω r =>
      (abs_comb_le s e c (Finset.sum_nonneg fun _ _ => abs_nonneg _) hK hi.2.2 ω t r).trans
        (le_of_eq (by ring)))
  have hv : Small l m n νs fun i ω =>
      (∑ t ∈ Finset.range (n i), avg (νs i) fun r => B i t ω r ^ 2) - V :=
    (h.small_variance s e (fun j _ _ => c j) (fun j _ => Fine.const _) (C := ∑ j ∈ s, |c j|)
      fun j hj _ _ => hK j hj).congr fun i ω => by rw [integral_comb_sq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
    (by simpa using (h4.const_mul 2).add hv.lim)
  have := abs_integral_cos_sub_le (νs i) (hBp i) (V := V)
    (integral_nonneg fun z => sq_nonneg _) φ
  simp only [sum_mul_recEval, Real.norm_eq_abs]
  exact this

theorem charFun_gauss (S : GaussianPaths.{u}) (ρ : ℝ)
    {J : Type*} (s : Finset J) (e : J → Elem lam) (c : J → ℝ) :
    charFun (S.P.map fun ω => ∑ j ∈ s, c j * gaussEval S ρ ω (e j)) 1 =
      (Real.exp (-((∫ z, (∑ j ∈ s, c j * elemField ρ (e j) z) ^ 2 ∂chanMeasure lam) / 2)) : ℝ) := by
  classical
  have hm : ∀ s : Finset J, MemLp (fun z => ∑ j ∈ s, c j * elemField ρ (e j) z) 2
      (chanMeasure lam) := fun s => memLp_finsetSum _ fun j _ => (memLp_elemField ρ (e j)).const_mul _
  have hae : ∀ s : Finset J, (fun ω => ∑ j ∈ s, c j * gaussEval S ρ ω (e j)) =ᵐ[S.P]
      wint S lam fun z => ∑ j ∈ s, c j * elemField ρ (e j) z := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : wint S lam (fun _ => (0 : ℝ)) = 0 := by
        simpa using wint_smul (S := S) (memLp_elemField (lam := lam) ρ none) 0
      simp only [Finset.sum_empty, h0]
      exact (Lp.coeFn_zero ℝ 2 S.P).symm
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [wint_add ((memLp_elemField ρ (e a)).const_mul _) (hm s),
        wint_smul (memLp_elemField ρ (e a))]
      filter_upwards [ih, gaussEval_ae S ρ (e a), Lp.coeFn_add (c a • wint S lam (elemField ρ (e a)))
        (wint S lam fun z => ∑ j ∈ s, c j * elemField ρ (e j) z),
        Lp.coeFn_smul (c a) (wint S lam (elemField ρ (e a)))] with ω h1 h2 h3 h4
      rw [h3, Pi.add_apply, h4, h1, h2]; rfl
  rw [Measure.map_congr (hae s), (hasLaw_wint (hm s)).map_eq, charFun_gaussianReal]
  have h0 : 0 ≤ ∫ z, (∑ j ∈ s, c j * elemField ρ (e j) z) ^ 2 ∂chanMeasure lam :=
    integral_nonneg fun z => sq_nonneg _
  rw [Complex.ofReal_exp]
  congr 1
  rw [show (((∫ z, (∑ j ∈ s, c j * elemField ρ (e j) z) ^ 2 ∂chanMeasure lam).toNNReal : ℝ≥0) : ℂ)
    = ((∫ z, (∑ j ∈ s, c j * elemField ρ (e j) z) ^ 2 ∂chanMeasure lam : ℝ) : ℂ) by
      exact_mod_cast congrArg Complex.ofReal (Real.coe_toNNReal _ h0)]
  push_cast
  ring

theorem measurable_gaussEval (S : GaussianPaths.{u}) (ρ : ℝ) (e : Elem lam) :
    Measurable fun ω => gaussEval S ρ ω e := by
  match e with
  | none =>
    exact ((Lp.stronglyMeasurable (S.endSum lam .price)).measurable.const_mul (ρ)).add
      ((Lp.stronglyMeasurable (S.endSum lam .orth)).measurable.const_mul (√(1 - ρ ^ 2)))
  | some z => exact measurable_path S lam _ _ _

theorem measurable_cyl (S : GaussianPaths.{u}) (ρ : ℝ) {Φ : (Elem lam → ℝ) → ℝ}
    (hΦ : IsCyl Φ) : Measurable fun ω => Φ (gaussEval S ρ ω) := by
  classical
  obtain ⟨hc, F, hF⟩ := hΦ
  have e : (fun ω => Φ (gaussEval S ρ ω)) = (fun y : F → ℝ =>
      Φ fun e => if h : e ∈ F then y ⟨e, h⟩ else 0) ∘ fun ω (e : F) => gaussEval S ρ ω e.1 := by
    ext ω
    refine hF fun e he => ?_
    simp [Finset.mem_coe.1 he]
  rw [e]
  refine Measurable.comp (Continuous.measurable (hc.comp (continuous_pi fun e => ?_)))
    (Measurable.of_eval fun e => measurable_gaussEval S ρ e.1)
  by_cases h : e ∈ F
  · simpa [h] using continuous_apply (⟨e, h⟩ : F)
  · simpa [h] using continuous_const

theorem inner_toLp_eq {F : Type*} [Fintype F] (y : F → ℝ) (t : EuclideanSpace ℝ F) :
    ⟪(WithLp.toLp 2 y : EuclideanSpace ℝ F), t⟫_ℝ = ∑ j, t j * y j := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp

/-! ### Functions of the statistics on the record -/

namespace IsCyl

variable {Φ Ψ : (Elem lam → ℝ) → ℝ}

theorem coord (e : Elem lam) : IsCyl fun x : Elem lam → ℝ => x e :=
  ⟨continuous_apply e, {e}, fun _ _ h => h e (by simp)⟩

theorem const (c : ℝ) : IsCyl fun _ : Elem lam → ℝ => c :=
  ⟨continuous_const, ∅, fun _ _ _ => rfl⟩

theorem comp (h : IsCyl Φ) {f : ℝ → ℝ} (hf : Continuous f) : IsCyl fun x => f (Φ x) := by
  obtain ⟨hc, F, hF⟩ := h
  exact ⟨hf.comp hc, F, fun x y e => congrArg f (hF e)⟩

theorem comp₂ (h : IsCyl Φ) (h' : IsCyl Ψ) {f : ℝ → ℝ → ℝ}
    (hf : Continuous fun z : ℝ × ℝ => f z.1 z.2) : IsCyl fun x => f (Φ x) (Ψ x) := by
  classical
  obtain ⟨hc, F, hF⟩ := h
  obtain ⟨hc', F', hF'⟩ := h'
  refine ⟨hf.comp (hc.prodMk hc'), F ∪ F', fun x y e => ?_⟩
  exact congrArg₂ f (hF fun i hi => e i (by simp_all)) (hF' fun i hi => e i (by simp_all))

theorem add (h : IsCyl Φ) (h' : IsCyl Ψ) : IsCyl fun x => Φ x + Ψ x :=
  h.comp₂ h' (f := fun a b => a + b) (by fun_prop)

theorem sub (h : IsCyl Φ) (h' : IsCyl Ψ) : IsCyl fun x => Φ x - Ψ x :=
  h.comp₂ h' (f := fun a b => a - b) (by fun_prop)

theorem mul (h : IsCyl Φ) (h' : IsCyl Ψ) : IsCyl fun x => Φ x * Ψ x :=
  h.comp₂ h' (f := fun a b => a * b) (by fun_prop)

theorem sum {J : Type*} (s : Finset J) {Φ : J → (Elem lam → ℝ) → ℝ} (h : ∀ j ∈ s, IsCyl (Φ j)) :
    IsCyl fun x => ∑ j ∈ s, Φ j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A continuous function of finitely many statistics is measurable and bounded on the record. -/
@[aesop 30% apply (transparency! := default) (rule_sets := [Measurable])]
theorem fine (hΦ : IsCyl Φ) {R : Set ℝ} {m n : ℕ} {g : Score → R → ℝ} (hg : ∀ a, Fine (g a))
    {A : Type*} [MeasurableSpace A] {k : A → Record R m n} (hk : Measurable k) :
    Fine fun a => Φ (recEval g (k a)) := by
  classical
  obtain ⟨hc, F, hF⟩ := hΦ
  let P : (F → ℝ) → ℝ := fun y => Φ fun e => if h : e ∈ F then y ⟨e, h⟩ else 0
  have hP : Continuous P := hc.comp (continuous_pi fun e => by
    by_cases h : e ∈ F
    · simpa [h] using continuous_apply (⟨e, h⟩ : F)
    · simpa [h] using continuous_const)
  have e : (fun a => Φ (recEval g (k a))) = fun a => P fun e : F => recEval g (k a) e.1 := by
    ext a
    refine hF fun e he => ?_
    simp [Finset.mem_coe.1 he]
  have hb : ∀ e : F, Fine fun a => recEval g (k a) e.1 := fun e => fine_recEval hg _ hk
  choose C hC using fun e => (hb e).2
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := fun e : F => -C e) (b := C)).exists_bound_of_continuousOn
    hP.continuousOn
  rw [e]
  exact ⟨hP.measurable.comp (measurable_pi_iff.2 fun e => (hb e).1), D, fun a =>
    hD _ ⟨fun e => (abs_le.1 (hC e a)).1, fun e => (abs_le.1 (hC e a)).2⟩⟩

end IsCyl

/-- **Joint limit along sequences.** Along a regime the expectation of a bounded continuous function
of finitely many statistics of the fair record converges to its expectation in the Gaussian model.
-/
theorem MagRegime.tendsto_cyl_seq (S : GaussianPaths.{u}) {m n : ℕ → ℕ} {R : ℕ → Set ℝ}
    {νs : ∀ i, Measure (R i)} [∀ i, IsProbabilityMeasure (νs i)] {ρ : ℝ}
    {g : ∀ i, Score → R i → ℝ} {ct : ℕ → ℝ} (h : MagRegime atTop m n νs lam ρ g ct)
    {Φ : (Elem lam → ℝ) → ℝ} (hΦ : IsCyl Φ) {C : ℝ} (hb : ∀ x, |Φ x| ≤ C) :
    Tendsto (fun i => ∫ ω, Φ (recEval (g i) ω) ∂fairLaw (m i) (n i) (νs i)) atTop
      (𝓝 (∫ ω, Φ (gaussEval S ρ ω) ∂S.P)) := by
  classical
  obtain ⟨hc, F, hF⟩ := hΦ
  let X : ∀ i, Record (R i) (m i) (n i) → EuclideanSpace ℝ F :=
    fun i ω => WithLp.toLp 2 fun e : F => recEval (g i) ω e.1
  let X' : S.Ω → EuclideanSpace ℝ F := fun ω => WithLp.toLp 2 fun e : F => gaussEval S ρ ω e.1
  have hX' : Measurable X' := (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun e => measurable_gaussEval S ρ e.1)
  have hX : ∀ i, Measurable (X i) := fun i => (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun e => (fine_recEval (h.fine i) e.1 measurable_id).1)
  have hdist : TendstoInDistribution X atTop X' (fun i => fairLaw (m i) (n i) (νs i)) S.P := by
    refine TendstoInDistribution.of_tendsto_charFun (fun i => (hX i).aemeasurable)
      hX'.aemeasurable fun t => ?_
    have e1 : ∀ i, charFun ((fairLaw (m i) (n i) (νs i)).map (X i)) t =
        ((∫ ω, Real.cos (0 + ∑ j : F, t j * recEval (g i) ω j.1)
          ∂fairLaw (m i) (n i) (νs i) : ℝ) : ℂ) +
        ((∫ ω, Real.cos (-(Real.pi / 2) + ∑ j : F, t j * recEval (g i) ω j.1)
          ∂fairLaw (m i) (n i) (νs i) : ℝ) : ℂ) * Complex.I := fun i => by
      have fg := h.fine i
      have i1 : Integrable (fun ω : Record (R i) (m i) (n i) =>
          Real.cos (0 + ∑ j : F, t j * recEval (g i) ω j.1)) (fairLaw (m i) (n i) (νs i)) := of_shape
      have i2 : Integrable (fun ω : Record (R i) (m i) (n i) =>
          Real.cos (-(Real.pi / 2) + ∑ j : F, t j * recEval (g i) ω j.1))
          (fairLaw (m i) (n i) (νs i)) := of_shape
      rw [charFun_apply, integral_map (hX i).aemeasurable (by fun_prop),
        ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
        ← integral_add i1.ofReal (i2.ofReal.mul_const _)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have e2 : ⟪X i ω, t⟫_ℝ = ∑ j : F, t j * recEval (g i) ω j.1 :=
        inner_toLp_eq _ _
      show Complex.exp (((⟪X i ω, t⟫_ℝ : ℝ) : ℂ) * Complex.I) = _
      show _ = ((Real.cos (0 + ∑ j : F, t j * recEval (g i) ω j.1) : ℝ) : ℂ) +
        ((Real.cos (-(Real.pi / 2) + ∑ j : F, t j * recEval (g i) ω j.1) : ℝ) : ℂ) * Complex.I
      rw [e2, Complex.exp_mul_I, zero_add, neg_add_eq_sub, Real.cos_sub_pi_div_two,
        Complex.ofReal_cos, Complex.ofReal_sin]
    have e3 : charFun (S.P.map X') t = (Real.exp (-((∫ z, (∑ j : F, t j * elemField ρ j.1 z) ^ 2
        ∂chanMeasure lam) / 2)) : ℝ) := by
      rw [← charFun_gauss S ρ Finset.univ (fun j : F => j.1) fun j => t j,
        charFun_apply, charFun_apply, integral_map hX'.aemeasurable (by fun_prop),
        integral_map (Finset.measurable_sum _ fun j _ =>
          (measurable_gaussEval S ρ j.1).const_mul _).aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show Complex.exp (((⟪X' ω, t⟫_ℝ : ℝ) : ℂ) * Complex.I) = _
      rw [inner_toLp_eq]
      simp
    simp only [e1]
    rw [e3]
    have c1 := h.tendsto_cos_comb Finset.univ (fun j : F => j.1) (fun j => t j) 0
    have c2 := h.tendsto_cos_comb Finset.univ (fun j : F => j.1) (fun j => t j) (-(Real.pi / 2))
    rw [Real.cos_neg, Real.cos_pi_div_two, zero_mul] at c2
    rw [Real.cos_zero, one_mul] at c1
    have := ((Complex.continuous_ofReal.tendsto _).comp c1).add
      (((Complex.continuous_ofReal.tendsto _).comp c2).mul_const Complex.I)
    simpa using this
  let Ψ : BoundedContinuousFunction (EuclideanSpace ℝ F) ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => Φ fun e => if h : e ∈ F then y ⟨e, h⟩ else 0)
    (hc.comp (continuous_pi fun e => by
      by_cases h : e ∈ F
      · simp only [h, dite_true]; fun_prop
      · simpa [h] using continuous_const)) C (fun y => hb _)
  have hfin := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun i => (hX i).aemeasurable) hX'.aemeasurable).1 hdist Ψ
  have g1 : ∀ i ω, Ψ (X i ω) = Φ (recEval (g i) ω) := fun i ω => hF fun e he => by
    simp [X, Finset.mem_coe.1 he]
  have g2 : ∀ ω, Ψ (X' ω) = Φ (gaussEval S ρ ω) := fun ω => hF fun e he => by
    simp [X', Finset.mem_coe.1 he]
  simpa only [g1, g2] using hfin

end ConditionalDriftTestPower
