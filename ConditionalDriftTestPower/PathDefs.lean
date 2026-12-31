/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.GaussianBasics
public import ConditionalDriftTestPower.FilterBasics
public import ConditionalDriftTestPower.EndpointClock
public import ConditionalDriftTestPower.ClockBasics

/-!
# Channel fields, grids and step fields
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

instance : MeasurableSpace Score := ⊤

instance : MeasurableSingletonClass Score := ⟨fun _ => trivial⟩

instance : DecidableEq Score := fun a b => match a, b with
  | .price, .price => isTrue rfl
  | .orth, .orth => isTrue rfl
  | .price, .orth => isFalse nofun
  | .orth, .price => isFalse nofun

instance : Fintype Score := ⟨{.price, .orth}, fun a => by cases a <;> simp⟩

/-- The measure on kind of process, channel and time: one copy of `dA` for each kind. -/
noncomputable def chanMeasure (lam : ℝ≥0∞) : Measure (Score × Channel lam × ℝ) :=
  Measure.count.prod (clockMeasure lam)

/-- A deterministic field `g` for the price paths and `h` for the orthogonal paths. -/
def pairField {lam : ℝ≥0∞} (g h : Channel lam × ℝ → ℝ) (z : Score × Channel lam × ℝ) : ℝ :=
  match z.1 with
  | .price => g z.2
  | .orth => h z.2

/-- The sigma-algebra of the observed paths up to time `x`. -/
@[instance_reducible]
noncomputable def GaussianPaths.pastPaths (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (x : ℝ) :
    MeasurableSpace S.Ω :=
  ⨆ (a : Score) (j : Channel lam) (y : Set.Icc (0 : ℝ) x),
    MeasurableSpace.comap (S.path lam a j y) inferInstance

/-- A finite partition `0 = x_0 < ⋯ < x_k = 1`. -/
structure Grid where
  /-- The number of intervals. -/
  size : ℕ
  /-- The partition points. -/
  time : Fin (size + 1) → ℝ
  time_zero : time 0 = 0
  time_last : time (Fin.last size) = 1
  time_strictMono : StrictMono time

/-- A step field on a grid for both kinds of processes. On each interval its coefficients are
bounded and measurable in the paths up to the left end. -/
structure StepField (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (p : Grid) where
  /-- The finite support. -/
  supp : Finset (Score × Channel lam)
  /-- The coefficients. -/
  coeff : Fin p.size → Score × Channel lam → S.Ω → ℝ
  past : ∀ i z, Measurable[S.pastPaths lam (p.time i.castSucc)] (coeff i z)
  bdd : ∃ C : ℝ, ∀ i z ω, |coeff i z ω| ≤ C
  zero_off : ∀ i, ∀ z ∉ supp, ∀ ω, coeff i z ω = 0

variable {S : GaussianPaths.{u}} {lam : ℝ≥0∞} {p : Grid}

/-- The increment of the path `z` over the interval with index `i`. -/
noncomputable def Grid.incr (p : Grid) (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (i : Fin p.size)
    (z : Score × Channel lam) (ω : S.Ω) : ℝ :=
  S.path lam z.1 z.2 (p.time i.succ) ω - S.path lam z.1 z.2 (p.time i.castSucc) ω

/-- The increment of the clock of channel `j` over the interval with index `i`. -/
noncomputable def Grid.mass (p : Grid) (lam : ℝ≥0∞) (i : Fin p.size) (j : ℕ) : ℝ :=
  (clock lam j (p.time i.succ) : ℝ) - clock lam j (p.time i.castSucc)

/-- The integral of a step field against the paths. -/
noncomputable def StepField.integral (v : StepField S lam p) (ω : S.Ω) : ℝ :=
  ∑ i, ∑ z ∈ v.supp, v.coeff i z ω * p.incr S lam i z ω

/-- The integral of the square of a step field. -/
noncomputable def StepField.energy (v : StepField S lam p) (ω : S.Ω) : ℝ :=
  ∑ i, ∑ z ∈ v.supp, v.coeff i z ω ^ 2 * p.mass lam i z.2

/-- The exponential density of a step field. -/
noncomputable def StepField.density (v : StepField S lam p) (ω : S.Ω) : ℝ :=
  Real.exp (v.integral ω - v.energy ω / 2)

/-- The cost `∫ c |g| dA` of a simple field. -/
noncomputable def SimpleField.cost (g : SimpleField S lam) (ζ : ℝ) (ω : S.Ω) : ℝ :=
  ∑ i : Fin g.size, ∑ j ∈ g.supp, driftBound ζ lam j * |g.coeff i j ω| *
    ((clock lam j (g.time i.succ) : ℝ) - clock lam j (g.time i.castSucc))

/-- The field of the alternative: `τ ρ` for the price paths and `τ σ` for the orthogonal paths. -/
noncomputable def altField (lam : ℝ≥0∞) (ρ : ℝ) (τ : ℝ≥0) :
    Score × Channel lam × ℝ → ℝ :=
  pairField (fun _ => τ * ρ) (fun _ => τ * √(1 - ρ ^ 2))

end ConditionalDriftTestPower
