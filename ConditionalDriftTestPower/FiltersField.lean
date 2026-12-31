/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.FiltersStep

/-!
# Simple fields of deterministic step functions

The integral of a deterministic simple field against the paths is the Gaussian integral of its value.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Filters

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞}

instance (lam : ℝ≥0∞) : IsFiniteMeasure (chanMeasure lam) :=
  inferInstanceAs (IsFiniteMeasure (Measure.count.prod (clockMeasure lam)))

/-- The deterministic simple field on channels in `J` whose coefficient on each grid cell is the
value of `g` at its right endpoint. -/
noncomputable def detField (S : GaussianPaths.{u}) (p : Grid) (J : Finset (Channel lam))
    (g : Channel lam × ℝ → ℝ) : SimpleField S lam where
  size := p.size
  time := p.time
  time_zero := p.time_zero
  time_last := p.time_last
  time_strictMono := p.time_strictMono
  supp := J
  coeff i j _ := g (j, p.time i.succ)
  coeff_past _ _ := isPastCylinder_const S lam _ _

variable {J : Finset (Channel lam)} {F : Finset ℝ} {g h : Channel lam × ℝ → ℝ} {p : Grid}

theorem detField_value (hg : IsStep J F g) (hp : Adapted p F) (ω : S.Ω) (z : Channel lam × ℝ) :
    (detField S p J g).value ω z = g z := (hg.eq_sum hp z).symm

theorem detField_energy (hg : IsStep J F g) (hp : Adapted p F) (ω : S.Ω) :
    (detField S p J g).energy ω = ∫ z, g z ^ 2 ∂clockMeasure lam :=
  ((hg.map (fun _ x => x ^ 2) (by simp)).integral_eq hp).symm

theorem detField_isBounded {ζ : ℝ} (hg : ∀ z, |g z| ≤ driftBound ζ lam z.1) :
    (detField S p J g).IsBounded ζ := fun _ _ _ _ => hg _

/-- The field that is `G` for the paths of kind `a` and zero for the other kind. -/
def single (a : Score) (G : Channel lam × ℝ → ℝ) (z : Score × Channel lam × ℝ) : ℝ :=
  if z.1 = a then G z.2 else 0

theorem single_price (G : Channel lam × ℝ → ℝ) : single .price G = pairField G fun _ => 0 := by
  ext ⟨a, z⟩; cases a <;> simp [single, pairField]

theorem single_orth (G : Channel lam × ℝ → ℝ) : single .orth G = pairField (fun _ => 0) G := by
  ext ⟨a, z⟩; cases a <;> simp [single, pairField]

theorem memLp_single (a : Score) {G : Channel lam × ℝ → ℝ} (hG : MemLp G 2 (clockMeasure lam)) :
    MemLp (single a G) 2 (chanMeasure lam) := by
  cases a
  · rw [single_price]; exact memLp_pairField hG MemLp.zero'
  · rw [single_orth]; exact memLp_pairField MemLp.zero' hG

theorem wint_zero : wint S lam (fun _ => 0) = 0 := by
  have := wint_smul (S := S) (lam := lam) (g := fun _ => 0) MemLp.zero' 0
  simpa using this

/-- Gaussian integrals are additive over finite sums, with representatives. -/
theorem wint_sum_ae {ι : Type*} (s : Finset ι) (c : ι → ℝ) (e : ι → Score × Channel lam × ℝ → ℝ)
    (X : ι → S.Ω → ℝ) (he : ∀ i, MemLp (e i) 2 (chanMeasure lam))
    (hX : ∀ i, wint S lam (e i) =ᵐ[S.P] X i) :
    MemLp (fun z => ∑ i ∈ s, c i * e i z) 2 (chanMeasure lam) ∧
      wint S lam (fun z => ∑ i ∈ s, c i * e i z) =ᵐ[S.P] fun ω => ∑ i ∈ s, c i * X i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨MemLp.zero', ?_⟩
    rw [wint_zero]
    exact Lp.coeFn_zero _ _ _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 : MemLp (fun z => c i * e i z) 2 (chanMeasure lam) := (he i).const_mul _
    refine ⟨h1.add ih.1, ?_⟩
    rw [wint_add h1 ih.1, wint_smul (he i)]
    filter_upwards [Lp.coeFn_add (c i • wint S lam (e i)) (wint S lam fun z => ∑ i ∈ s, c i * e i z),
      Lp.coeFn_smul (c i) (wint S lam (e i)), hX i, ih.2] with ω h2 h3 h4 h5
    rw [h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul]

theorem wint_simple (u : SimpleField S lam) (hu : ∀ i j ω ω', u.coeff i j ω = u.coeff i j ω')
    (a : Score) (ω₀ : S.Ω) :
    MemLp (single a (u.value ω₀)) 2 (chanMeasure lam) ∧
      wint S lam (single a (u.value ω₀)) =ᵐ[S.P] u.integral a := by
  classical
  have e1 : single a (u.value ω₀) = fun z => ∑ q ∈ Finset.univ ×ˢ u.supp, u.coeff q.1 q.2 ω₀ *
      Set.indicator {z : Score × Channel lam × ℝ | z.1 = a ∧ z.2.1 = q.2 ∧
        z.2.2 ∈ Set.Ioc (u.time q.1.castSucc) (u.time q.1.succ)} (fun _ => 1) z := by
    ext ⟨b, k, x⟩
    rw [Finset.sum_product, single]
    split_ifs with hb
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only at hb
      simp [Set.indicator_apply, hb]
    · refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).symm
      simp only at hb
      simp [hb]
  have hm : ∀ q : Fin u.size × Channel lam, MeasurableSet
      {z : Score × Channel lam × ℝ | z.1 = a ∧ z.2.1 = q.2 ∧
        z.2.2 ∈ Set.Ioc (u.time q.1.castSucc) (u.time q.1.succ)} := fun q =>
    (measurable_fst (measurableSet_singleton a)).inter
      (((measurable_fst.comp measurable_snd) (measurableSet_singleton q.2)).inter
        ((measurable_snd.comp measurable_snd) measurableSet_Ioc))
  let P : Grid := ⟨u.size, u.time, u.time_zero, u.time_last, u.time_strictMono⟩
  have := wint_sum_ae (S := S) (Finset.univ ×ˢ u.supp) (fun q => u.coeff q.1 q.2 ω₀) _
    (fun q ω => S.path lam a q.2 (u.time q.1.succ) ω - S.path lam a q.2 (u.time q.1.castSucc) ω)
    (fun q => memLp_indicator_const 2 (hm q).nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _)))
    (fun q => wint_indicator a q.2 (time_mem P _).1 (time_lt P q.1).le (time_mem P _).2)
  rw [e1]
  refine ⟨this.1, this.2.trans (ae_of_all _ fun ω => ?_)⟩
  simp only
  rw [Finset.sum_product, SimpleField.integral]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hu i j ω₀ ω]

theorem wint_single_step (hg : IsStep J F g) (hp : Adapted p F) (a : Score) :
    wint S lam (single a g) =ᵐ[S.P] (detField S p J g).integral a := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure S.P
  have := (wint_simple (detField S p J g) (fun _ _ _ _ => rfl) a ω₀).2
  rwa [show (detField S p J g).value ω₀ = g from funext (detField_value hg hp ω₀)] at this

theorem pairField_eq (g h : Channel lam × ℝ → ℝ) :
    pairField g h = fun z => single .price g z + single .orth h z := by
  ext ⟨a, z⟩; cases a <;> simp [single, pairField]

theorem wint_pair {g h : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam))
    (hh : MemLp h 2 (clockMeasure lam)) : wint S lam (pairField g h) =ᵐ[S.P]
      fun ω => wint S lam (single .price g) ω + wint S lam (single .orth h) ω := by
  rw [pairField_eq, wint_add (memLp_single _ hg) (memLp_single _ hh)]
  exact Lp.coeFn_add _ _

theorem integral_pair_mul {g h g' h' : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam))
    (hh : MemLp h 2 (clockMeasure lam)) (hg' : MemLp g' 2 (clockMeasure lam))
    (hh' : MemLp h' 2 (clockMeasure lam)) :
    ∫ z, pairField g h z * pairField g' h' z ∂chanMeasure lam =
      ∫ y, g y * g' y ∂clockMeasure lam + ∫ y, h y * h' y ∂clockMeasure lam :=
  integral_chanMeasure ((memLp_pairField hg hh).integrable_mul (memLp_pairField hg' hh'))

theorem integral_pair_sq {g h : Channel lam × ℝ → ℝ} (hg : MemLp g 2 (clockMeasure lam))
    (hh : MemLp h 2 (clockMeasure lam)) :
    ∫ z, pairField g h z ^ 2 ∂chanMeasure lam =
      ∫ y, g y ^ 2 ∂clockMeasure lam + ∫ y, h y ^ 2 ∂clockMeasure lam := by
  simpa only [sq] using integral_pair_mul hg hh hg hh

/-- The null density of two deterministic step fields is a Gaussian exponential. -/
theorem nullDensity_detField (hF : ∀ x ∈ F, x ∈ Set.Icc (0 : ℝ) 1) (hg : IsStep J F g)
    (hh : IsStep J F h) (hp : Adapted p F) :
    nullDensity (detField S p J g) (detField S p J h) =ᵐ[S.P] fun ω =>
      Real.exp (wint S lam (pairField g h) ω - (∫ z, pairField g h z ^ 2 ∂chanMeasure lam) / 2) := by
  filter_upwards [wint_pair (S := S) (hg.memLp hF) (hh.memLp hF),
    wint_single_step (S := S) hg hp .price, wint_single_step (S := S) hh hp .orth] with ω h1 h2 h3
  rw [h1, h2, h3, nullDensity, detField_energy hg hp, detField_energy hh hp,
    integral_pair_sq (hg.memLp hF) (hh.memLp hF)]

end ConditionalDriftTestPower.Filters
