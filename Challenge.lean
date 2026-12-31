/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Power against crash-sized price moves: statements

A record of price signs and price magnitudes is tested against the null hypothesis that the
absolute conditional mean of each price change is at most `ζ / √h` times its conditional root mean
square. The null laws may use every magnitude of a Borel set `R ⊆ (0, ∞)`, which may be unbounded.
The alternative has hidden fair signs indexed by the last `m` price signs, and independent
magnitudes of a law `ν` on `R`.

Fix `0 < α < 1` and `ζ > 0`. For a design `N` let `M_N = sup R`, `v_N = E_ν R²` and
`ρ_N = E_ν R / √v_N`. The main theorem is stated here, with its proof left out, in three parts.

* **(A)** At each `0 ≤ τ ≤ √h`, a finite bound on the power of every test that has level `α` under
  the martingale laws.
* **(B)** Along designs with `m, n, h → ∞` and `n / 2^m → λ ∈ [0, ∞]`, if
  `M_N / √(v_N min(n, h)) → ∞`, the best power tends to `α`, uniformly over `0 ≤ τ ≤ T` for each
  finite `T ≥ 0`.
* **(C)** Along such designs, if `M_N / √(v_N min(n, h)) → 0`, `ρ_N → ρ ∈ (0, 1)` and the normalized
  squared magnitudes `R² / v_N` have negligible tails, the closed sets of power curves converge in
  Hausdorff distance to that of an explicit Gaussian testing problem, and the best power has a
  normal limit at each fixed `τ ≥ 0`.

The file imports only Mathlib and defines every object it uses.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## 1. Power curves

A power curve is a continuous function of the signal strength `τ ∈ [0, ∞)`. Curves live in
`C(ℝ≥0, ℝ)`, and the curves with values in `[0, 1]` form the set `curveSpace`, which is the space
`C([0, ∞), [0, 1])` of the source. The metric `curveDist` induces the compact-open topology on it,
so the closures below are closures for this metric. -/

/-- The space `C([0, ∞), [0, 1])`, as a set of real-valued continuous functions. -/
def curveSpace : Set C(ℝ≥0, ℝ) := {p | ∀ τ, 0 ≤ p τ ∧ p τ ≤ 1}

/-- The metric `d(p, q) = ∑_{l ≥ 1} 2^{-l} sup_{0 ≤ τ ≤ l} |p(τ) - q(τ)|`.
The summation index `l : ℕ` below stands for `l + 1` in the source. It is used only for curves in
`curveSpace`, where every supremum is at most one and the series converges. -/
noncomputable def curveDist (p q : C(ℝ≥0, ℝ)) : ℝ :=
  ∑' l : ℕ, (1 / 2 : ℝ) ^ (l + 1) * ⨆ τ : Set.Icc (0 : ℝ≥0) ((l : ℝ≥0) + 1), |p τ - q τ|

/-- The Hausdorff distance of two sets of curves for the metric `curveDist`: the infimum of all
radii `r ≥ 0` such that each curve of either set is within `r` of some curve of the other set.
It takes values in `[0, ∞]`, so it is `∞`, and not a default value, when no radius works. -/
noncomputable def curveHausdorff (A B : Set C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : (∀ p ∈ A, ∃ q ∈ B, curveDist p q ≤ r) ∧ ∀ q ∈ B, ∃ p ∈ A, curveDist p q ≤ r),
    (r : ℝ≥0∞)

/-! ## 2. Designs

A design fixes the word length `m`, the record length `n`, the set `R` of magnitudes that the null
laws may use, and the law `ν` of the magnitudes under the alternative. -/

/-- One design of the sequence indexed by `N`. -/
structure WordDesign where
  /-- The word length `m`. -/
  m : ℕ
  /-- The number `n` of price changes. -/
  n : ℕ
  one_le_m : 1 ≤ m
  two_le_n : 2 ≤ n
  /-- The set `R_N` of allowed magnitudes, a nonempty Borel subset of `(0, ∞)`. It may be
  unbounded. -/
  radii : Set ℝ
  measurable_radii : MeasurableSet radii
  radii_nonempty : radii.Nonempty
  radii_pos : ∀ r ∈ radii, 0 < r
  /-- The probability law `ν_N` on `R_N`. It need not charge every point or every open part of
  `R_N`. -/
  law : Measure radii
  prob : IsProbabilityMeasure law
  /-- The second moment `v_N` is finite. -/
  finite_moment : Integrable (fun r : radii => (r : ℝ) ^ 2) law

/-- The second moment `v = E_ν R²`. -/
noncomputable def secondMoment {R : Set ℝ} (ν : Measure R) : ℝ := ∫ r, (r : ℝ) ^ 2 ∂ν

/-- The ratio `ρ = E_ν R / √v`. -/
noncomputable def rho {R : Set ℝ} (ν : Measure R) : ℝ := (∫ r, (r : ℝ) ∂ν) / √(secondMoment ν)

/-- The supremum `M ∈ [0, ∞]` of a set of magnitudes. It is `∞` when the set is unbounded. -/
noncomputable def supRadius (R : Set ℝ) : ℝ≥0∞ := ⨆ r ∈ R, ENNReal.ofReal r

/-- The clock `h = n (n - 1) / (2 D)` with `D = 2^m`. Under independent fair signs it is the
expected number of pairs of times with matching words. -/
noncomputable def pairClock (m n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1) / (2 * 2 ^ m)

/-- The clock `h_N` of a design. -/
noncomputable def WordDesign.h (d : WordDesign) : ℝ := pairClock d.m d.n

/-- The ratio `M_N / √(v_N min(n, h)) ∈ [0, ∞]`. -/
noncomputable def WordDesign.radiusRatio (d : WordDesign) : ℝ≥0∞ :=
  supRadius d.radii / ENNReal.ofReal √(secondMoment d.law * min (d.n : ℝ) d.h)

/-- The normalized tail moment `E_ν[(R² / v) 1{R² > K v}]`, as a number in `[0, ∞]`. -/
noncomputable def tailMoment {R : Set ℝ} (ν : Measure R) (K : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in {r : R | K * secondMoment ν < (r : ℝ) ^ 2}, ENNReal.ofReal ((r : ℝ) ^ 2 / secondMoment ν) ∂ν

/-! ## 3. The record, the null laws and the level of a test

Signs are elements of `ℤˣ = {1, -1}` and magnitudes are elements of the set `R`. -/

/-- The observed record: the `m` initial signs `S_{1-m}, …, S_0` in this order, followed by the
pairs `(S_t, R_t)` for `t = 1, …, n`. The index `t : Fin n` stands for time `t + 1` of the source.
Since every magnitude is positive, observing `X_t = S_t R_t` is the same as observing this pair. -/
abbrev Record (R : Set ℝ) (m n : ℕ) : Type := (Fin m → ℤˣ) × (Fin n → ℤˣ × R)

/-- The sign `S_t` as a real number. -/
def signValue {R : Set ℝ} {m n : ℕ} (t : Fin n) (ω : Record R m n) : ℝ := (((ω.2 t).1 : ℤ) : ℝ)

/-- The price change `X_t = S_t R_t`. -/
def priceChange {R : Set ℝ} {m n : ℕ} (t : Fin n) (ω : Record R m n) : ℝ :=
  signValue t ω * ((ω.2 t).2 : ℝ)

/-- The bound `κ = ζ / √h` on the standardized conditional drift. -/
noncomputable def driftCap (ζ : ℝ) (m n : ℕ) : ℝ := ζ / √(pairClock m n)

/-- What is observed strictly before the pair with index `t`: all initial signs and all earlier
pairs. -/
def history {R : Set ℝ} {m n : ℕ} (t : Fin n) (ω : Record R m n) :
    (Fin m → ℤˣ) × ({s : Fin n // s < t} → ℤˣ × R) :=
  (ω.1, fun s => ω.2 s.1)

/-- The sigma-algebra of the observed past just before the pair with index `t`. -/
@[instance_reducible]
def pastSigma {R : Set ℝ} {m n : ℕ} (t : Fin n) : MeasurableSpace (Record R m n) :=
  MeasurableSpace.comap (history t) inferInstance

/-- A null law: any probability law `Q` on the record, with an arbitrary law of the initial signs
and any magnitudes in `R`, such that at every time `E_Q X_t²` is finite and, `Q`-almost surely,
`|E_Q[X_t | past]| ≤ κ √(E_Q[X_t² | past])`. -/
def IsNullLaw {R : Set ℝ} {m n : ℕ} (ζ : ℝ) (Q : Measure (Record R m n)) : Prop :=
  IsProbabilityMeasure Q ∧ ∀ t : Fin n,
    Integrable (fun ω => priceChange t ω ^ 2) Q ∧
    ∀ᵐ ω ∂Q, |(Q[priceChange t | pastSigma t]) ω| ≤
      driftCap ζ m n * √((Q[fun ω' => priceChange t ω' ^ 2 | pastSigma t]) ω)

/-- A martingale law: a probability law on the record for which every `E_Q X_t²` is finite and every
`E_Q[X_t | past]` is zero almost surely. For `ζ ≥ 0` these are exactly the null laws with
`E_Q[X_t | past] = 0` at every time, because zero satisfies the bound of `IsNullLaw`. -/
def IsMartingaleLaw {R : Set ℝ} {m n : ℕ} (Q : Measure (Record R m n)) : Prop :=
  IsProbabilityMeasure Q ∧ ∀ t : Fin n,
    Integrable (fun ω => priceChange t ω ^ 2) Q ∧ Q[priceChange t | pastSigma t] =ᵐ[Q] 0

/-- A test: a measurable function of the record with values in `[0, 1]`. -/
def IsTest {R : Set ℝ} {m n : ℕ} (φ : Record R m n → ℝ) : Prop :=
  Measurable φ ∧ ∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1

/-- A level-`α` test: its expectation is at most `α` under every null law. -/
def IsLevelTest {R : Set ℝ} {m n : ℕ} (α ζ : ℝ) (φ : Record R m n → ℝ) : Prop :=
  IsTest φ ∧ ∀ Q : Measure (Record R m n), IsNullLaw ζ Q → ∫ ω, φ ω ∂Q ≤ α

/-! ## 4. The alternative laws and the record power curves -/

/-- The law of a random sign with mean `θ ∈ [-1, 1]`. A fair sign has `θ = 0`. -/
noncomputable def signLaw (θ : ℝ) : Measure ℤˣ :=
  ENNReal.ofReal ((1 + θ) / 2) • Measure.dirac 1 +
    ENNReal.ofReal ((1 - θ) / 2) • Measure.dirac (-1)

/-- Drop the oldest sign of a word and append the new sign `s`. -/
def shiftWord {m : ℕ} (w : Fin m → ℤˣ) (s : ℤˣ) : Fin m → ℤˣ :=
  fun k => if h : k.1 + 1 < m then w ⟨k.1 + 1, h⟩ else s

/-- The sign word `W_t` seen before the pair with index `t`, when the signs are generated one after
another by `S_t = H_{W_t} E_t` from the initial signs `s₀`, the hidden signs `H` and the noises
`E`. -/
def signWord {m n : ℕ} (s₀ : Fin m → ℤˣ) (H : (Fin m → ℤˣ) → ℤˣ) (E : Fin n → ℤˣ) :
    ℕ → (Fin m → ℤˣ)
  | 0 => s₀
  | t + 1 =>
    if h : t < n then shiftWord (signWord s₀ H E t) (H (signWord s₀ H E t) * E ⟨t, h⟩)
    else signWord s₀ H E t

/-- The ingredients of the alternative: the initial signs, one hidden sign `H_w` for each of the
`2^m` sign words `w`, the `n` sign noises and the `n` magnitudes. The record shows the initial
signs, the emitted signs `S_t = H_{W_t} E_t` and the magnitudes, not the hidden signs or the noises
separately. -/
abbrev Ingredients (R : Set ℝ) (m n : ℕ) : Type :=
  (Fin m → ℤˣ) × ((Fin m → ℤˣ) → ℤˣ) × (Fin n → ℤˣ) × (Fin n → R)

/-- The joint law of the ingredients. All are independent. Initial and hidden signs are fair, the
sign noises have mean `θ` and the magnitudes have law `ν`. -/
noncomputable def ingredientLaw {R : Set ℝ} (m n : ℕ) (θ : ℝ) (ν : Measure R) :
    Measure (Ingredients R m n) :=
  (Measure.pi fun _ => signLaw 0).prod
    ((Measure.pi fun _ => signLaw 0).prod
      ((Measure.pi fun _ => signLaw θ).prod (Measure.pi fun _ => ν)))

/-- The record built from the ingredients by `S_t = H_{W_t} E_t`. -/
def buildRecord {R : Set ℝ} {m n : ℕ} (z : Ingredients R m n) : Record R m n :=
  (z.1, fun t => (z.2.1 (signWord z.1 z.2.1 z.2.2.1 t.1) * z.2.2.1 t, z.2.2.2 t))

/-- The mean `θ = (min(τ, √h) / √h)^{1/2}` of the sign noises at strength `τ`. It is
`(τ / √h)^{1/2}` for `τ ≤ √h` and stays equal to one beyond `√h`. -/
noncomputable def noiseMean (m n : ℕ) (τ : ℝ≥0) : ℝ :=
  √(min (τ : ℝ) √(pairClock m n) / √(pairClock m n))

/-- The alternative law `P_{min(τ, √h)}` of the record, with magnitudes of law `ν`. -/
noncomputable def alternativeLaw {R : Set ℝ} (m n : ℕ) (ν : Measure R) (τ : ℝ≥0) :
    Measure (Record R m n) :=
  (ingredientLaw m n (noiseMean m n τ) ν).map buildRecord

/-- The power `E φ` of the test `φ` under the alternative at strength `τ`. As a function of `τ`
this is the power curve of `φ`. -/
noncomputable def power {R : Set ℝ} {m n : ℕ} (ν : Measure R) (φ : Record R m n → ℝ) (τ : ℝ≥0) :
    ℝ :=
  ∫ ω, φ ω ∂alternativeLaw m n ν τ

/-- The best power `β(τ)`: the supremum of the power at `τ` over all level-`α` tests. -/
noncomputable def bestPower {R : Set ℝ} (α ζ : ℝ) (m n : ℕ) (ν : Measure R) (τ : ℝ≥0) : ℝ :=
  sSup {x | ∃ φ : Record R m n → ℝ, IsLevelTest α ζ φ ∧ x = power ν φ τ}

/-- The set `𝒜` of the power curves of all level-`α` tests. -/
def recordCurves {R : Set ℝ} (α ζ : ℝ) (m n : ℕ) (ν : Measure R) : Set C(ℝ≥0, ℝ) :=
  {p | ∃ φ : Record R m n → ℝ, IsLevelTest α ζ φ ∧ ∀ τ, p τ = power ν φ τ}

/-- The best power `β_N(τ)` of a design. -/
noncomputable def WordDesign.beta (d : WordDesign) (α ζ : ℝ) (τ : ℝ≥0) : ℝ :=
  bestPower α ζ d.m d.n d.law τ

/-- The set `𝒜_N` of the power curves of a design. -/
def WordDesign.curves (d : WordDesign) (α ζ : ℝ) : Set C(ℝ≥0, ℝ) :=
  recordCurves α ζ d.m d.n d.law

/-- The conditional sign mean `d_t = E[S_t | past]` under the alternative at strength `τ`. -/
noncomputable def signDrift {R : Set ℝ} {m n : ℕ} (ν : Measure R) (τ : ℝ≥0) (t : Fin n) :
    Record R m n → ℝ :=
  (alternativeLaw m n ν τ)[signValue t | pastSigma t]

/-- The fraction `p_t(r) = ρ √v |d_t| / (r + ρ √v |d_t|)`. -/
noncomputable def crashFraction {R : Set ℝ} {m n : ℕ} (ν : Measure R) (τ : ℝ≥0) (r : ℝ) (t : Fin n)
    (ω : Record R m n) : ℝ :=
  rho ν * √(secondMoment ν) * |signDrift ν τ t ω| /
    (r + rho ν * √(secondMoment ν) * |signDrift ν τ t ω|)

/-- The signs of the record in one line. The initial signs `S_{1-m}, …, S_0` have positions
`0, …, m - 1`, and the sign of the pair with index `t` has position `m + t`. The value at positions
beyond the record is never used. -/
def lineSign {R : Set ℝ} {m n : ℕ} (ω : Record R m n) (p : ℕ) : ℤˣ :=
  if h : p < m then ω.1 ⟨p, h⟩ else if h' : p - m < n then (ω.2 ⟨p - m, h'⟩).1 else 1

/-- The current word `W_t = (S_{t-m}, …, S_{t-1})` of the record before the pair with index `t`. -/
def recordWord {R : Set ℝ} {m n : ℕ} (ω : Record R m n) (t : Fin n) : Fin m → ℤˣ :=
  fun k => lineSign ω (t.1 + k.1)

/-- The word score `T_t`: the sum of the signs `S_i` over the earlier times `i < t` with
`W_i = W_t`. -/
def wordScore {R : Set ℝ} {m n : ℕ} (t : Fin n) (ω : Record R m n) : ℝ :=
  ∑ i : Fin n with i < t ∧ recordWord ω i = recordWord ω t, signValue i ω

/-- The sequences of the source: `m, n, h → ∞` and `n / D → λ` in `[0, ∞]`. -/
structure IsRegime (d : ℕ → WordDesign) (lam : ℝ≥0∞) : Prop where
  words : Tendsto (fun N => (d N).m) atTop atTop
  length : Tendsto (fun N => (d N).n) atTop atTop
  clock : Tendsto (fun N => (d N).h) atTop atTop
  density : Tendsto (fun N => ((d N).n : ℝ≥0∞) / 2 ^ (d N).m) atTop (𝓝 lam)

/-- The tail condition `lim_{K → ∞} limsup_N E_{ν_N}[(R² / v_N) 1{R² > K v_N}] = 0`. -/
def HasNegligibleTails (d : ℕ → WordDesign) : Prop :=
  Tendsto (fun K : ℝ => limsup (fun N => tailMoment (d N).law K) atTop) atTop (𝓝 0)

/-! ## 5. The Gaussian path model -/

/-- The two kinds of observed Gaussian processes: `price` for `B_j` and `orth` for `C_j`. -/
inductive Score : Type
  | price
  | orth

/-- A probability space with independent standard Brownian motions, one for each kind of process
and each natural number. The channel processes of the model are these motions run at the channel
clocks. The results hold for every such space, and `gaussianPaths_exist` says that one exists. -/
structure GaussianPaths.{u} : Type (u + 1) where
  /-- The sample space. -/
  Ω : Type u
  /-- Its sigma-algebra. -/
  mΩ : MeasurableSpace Ω
  /-- The reference probability `G`. -/
  P : Measure Ω
  prob : IsProbabilityMeasure P
  /-- The driving Brownian motions. -/
  W : Score × ℕ → ℝ≥0 → Ω → ℝ
  measurable : ∀ z t, Measurable (W z t)
  brownian : ∀ z, IsBrownianReal (W z) P
  indep : iIndepFun (fun z ω t => W z t ω) P

/-- The sample space of `S` carries the sigma-algebra `S.mΩ`. -/
instance GaussianPaths.instMeasurableSpace.{u} (S : GaussianPaths.{u}) : MeasurableSpace S.Ω :=
  S.mΩ

/-- The reference measure of `S` is a probability measure, by the field `S.prob`. -/
instance GaussianPaths.instIsProbabilityMeasure.{u} (S : GaussianPaths.{u}) :
    IsProbabilityMeasure S.P :=
  S.prob

/-- The channels: `j = 1, 2, …` when `0 < λ < ∞`, and only `j = 1` when `λ = 0` or `λ = ∞`. -/
abbrev Channel (lam : ℝ≥0∞) : Type := {j : ℕ // 1 ≤ j ∧ (lam = 0 ∨ lam = ⊤ → j = 1)}

/-- `P(|U_y| = j)`, where `U_y` is the difference of two independent Poisson variables of mean
`y / 2` each. -/
noncomputable def skellamProb (y : ℝ≥0) (j : ℕ) : ℝ :=
  ((poissonMeasure (y / 2)).prod (poissonMeasure (y / 2))).real
    {a : ℕ × ℕ | |(a.1 : ℤ) - (a.2 : ℤ)| = (j : ℤ)}

/-- The density of the clock `A_j` at `0 ≤ x ≤ 1`. It is `(2 j² / λ) P(|U_{λ x}| = j)` when
`0 < λ < ∞`. For `λ = 0` or `λ = ∞` it is `2 x`, so that `A_1(x) = x²`. -/
noncomputable def clockDensity (lam : ℝ≥0∞) (j : ℕ) (x : ℝ) : ℝ :=
  if lam = 0 ∨ lam = ⊤ then 2 * x
  else 2 * (j : ℝ) ^ 2 / lam.toReal * skellamProb (lam.toNNReal * x.toNNReal) j

/-- The channel clock `A_j(x)`, the integral of its density over `[0, x]`. -/
noncomputable def clock (lam : ℝ≥0∞) (j : ℕ) (x : ℝ) : ℝ≥0 :=
  (∫ y in (0 : ℝ)..x, clockDensity lam j y).toNNReal

/-- The bound `c_j`: `ζ` when `λ = 0`, `0` when `λ = ∞`, and `ζ / j` otherwise. -/
noncomputable def driftBound (ζ : ℝ) (lam : ℝ≥0∞) (j : ℕ) : ℝ :=
  if lam = 0 then ζ else if lam = ⊤ then 0 else ζ / j

/-- The observed process `B_j(x)` (for `a = price`) or `C_j(x)` (for `a = orth`): a standard
Brownian motion run at time `A_j(x)`. -/
noncomputable def GaussianPaths.path.{u} (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (a : Score)
    (j : Channel lam) (x : ℝ) (ω : S.Ω) : ℝ :=
  S.W (a, j.1) (clock lam j.1 x) ω

/-- The sigma-algebra generated by all observed paths on `0 ≤ x ≤ 1`. -/
@[instance_reducible]
noncomputable def GaussianPaths.pathSigma.{u} (S : GaussianPaths.{u}) (lam : ℝ≥0∞) :
    MeasurableSpace S.Ω :=
  ⨆ (a : Score) (j : Channel lam) (x : Set.Icc (0 : ℝ) 1),
    MeasurableSpace.comap (S.path lam a j x) inferInstance

/-- `g` is a bounded continuous function of finitely many process values, of any kinds and
channels, at times in `[0, t]`. -/
def GaussianPaths.IsPastCylinder.{u} (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (t : ℝ)
    (g : S.Ω → ℝ) : Prop :=
  ∃ (N : ℕ) (a : Fin N → Score) (j : Fin N → Channel lam) (s : Fin N → ℝ)
    (F : BoundedContinuousFunction (Fin N → ℝ) ℝ),
    (∀ i, 0 ≤ s i ∧ s i ≤ t) ∧ ∀ ω, g ω = F fun i => S.path lam (a i) (j i) (s i) ω

/-- A simple field. It has finite channel support `supp` and a finite deterministic partition
`0 = x_0 < ⋯ < x_k = 1`. On the interval from `x_{i-1}` to `x_i` its coefficient in channel
`j ∈ supp` is a bounded continuous function of finitely many process values at times up to
`x_{i-1}`. Outside `supp` the field is zero, and there `coeff` is never used. -/
structure SimpleField.{u} (S : GaussianPaths.{u}) (lam : ℝ≥0∞) : Type u where
  /-- The number `k` of partition intervals. -/
  size : ℕ
  /-- The partition points `x_0, …, x_k`. -/
  time : Fin (size + 1) → ℝ
  time_zero : time 0 = 0
  time_last : time (Fin.last size) = 1
  time_strictMono : StrictMono time
  /-- The finite channel support. -/
  supp : Finset (Channel lam)
  /-- The coefficient on each interval and channel. -/
  coeff : Fin size → Channel lam → S.Ω → ℝ
  coeff_past : ∀ i j, S.IsPastCylinder lam (time i.castSucc) (coeff i j)

/-- The integral `∑_j ∫ u_j dB_j` (for `a = price`) or `∑_j ∫ u_j dC_j` (for `a = orth`) of a
simple field. -/
noncomputable def SimpleField.integral.{u} {S : GaussianPaths.{u}} {lam : ℝ≥0∞}
    (u : SimpleField S lam) (a : Score) (ω : S.Ω) : ℝ :=
  ∑ i : Fin u.size, ∑ j ∈ u.supp,
    u.coeff i j ω * (S.path lam a j (u.time i.succ) ω - S.path lam a j (u.time i.castSucc) ω)

/-- The integral `∑_j ∫ u_j² dA_j` of a simple field. -/
noncomputable def SimpleField.energy.{u} {S : GaussianPaths.{u}} {lam : ℝ≥0∞}
    (u : SimpleField S lam) (ω : S.Ω) : ℝ :=
  ∑ i : Fin u.size, ∑ j ∈ u.supp,
    u.coeff i j ω ^ 2 * ((clock lam j (u.time i.succ) : ℝ) - clock lam j (u.time i.castSucc))

/-- The bound `|u_j| ≤ c_j` at every point. -/
def SimpleField.IsBounded.{u} {S : GaussianPaths.{u}} {lam : ℝ≥0∞} (u : SimpleField S lam)
    (ζ : ℝ) : Prop :=
  ∀ i, ∀ j ∈ u.supp, ∀ ω, |u.coeff i j ω| ≤ driftBound ζ lam j

/-- The density
`Z(u, w) = exp(∑_j ∫ u_j dB_j + ∑_j ∫ w_j dC_j - ½ ∑_j ∫ (u_j² + w_j²) dA_j)`. -/
noncomputable def nullDensity.{u} {S : GaussianPaths.{u}} {lam : ℝ≥0∞} (u w : SimpleField S lam)
    (ω : S.Ω) : ℝ :=
  Real.exp (u.integral .price ω + w.integral .orth ω - (u.energy ω + w.energy ω) / 2)

/-- Every Brownian value is square integrable. -/
theorem GaussianPaths.memLp_two.{u} (S : GaussianPaths.{u}) (z : Score × ℕ) (t : ℝ≥0) :
    MemLp (S.W z t) 2 S.P :=
  ((S.brownian z).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- The sum `∑_j B_j(1)` or `∑_j C_j(1)` over all channels, in the Hilbert space `L²(G)`. -/
noncomputable def GaussianPaths.endSum.{u} (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (a : Score) :
    Lp ℝ 2 S.P :=
  ∑' j : Channel lam, (S.memLp_two (a, j.1) (clock lam j.1 1)).toLp (S.W (a, j.1) (clock lam j.1 1))

/-- The alternative density `L_τ = exp(τ Y - τ² / 2)` with
`Y = ρ ∑_j B_j(1) + σ ∑_j C_j(1)` and `σ = √(1 - ρ²)`. -/
noncomputable def GaussianPaths.altDensity.{u} (S : GaussianPaths.{u}) (lam : ℝ≥0∞) (ρ : ℝ)
    (τ : ℝ≥0) (ω : S.Ω) : ℝ :=
  Real.exp (τ * (ρ * S.endSum lam .price ω + √(1 - ρ ^ 2) * S.endSum lam .orth ω) -
    (τ : ℝ) ^ 2 / 2)

/-- A feasible Gaussian test: a `[0, 1]`-valued measurable function `f` of the observed paths with
`E_G[f Z(u, w)] ≤ α` for all simple `u, w` with `|u_j| ≤ c_j` and no bound on `w`. -/
def GaussianPaths.IsFeasible.{u} (S : GaussianPaths.{u}) (α ζ : ℝ) (lam : ℝ≥0∞) (f : S.Ω → ℝ) :
    Prop :=
  Measurable[S.pathSigma lam] f ∧ (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) ∧
    ∀ u w : SimpleField S lam, u.IsBounded ζ → ∫ ω, f ω * nullDensity u w ω ∂S.P ≤ α

/-- The set `𝒜^G_{λ,ρ}` of the curves `τ ↦ E_G[f L_τ]` of all feasible Gaussian tests. -/
def GaussianPaths.region.{u} (S : GaussianPaths.{u}) (α ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) :
    Set C(ℝ≥0, ℝ) :=
  {p | ∃ f : S.Ω → ℝ, S.IsFeasible α ζ lam f ∧ ∀ τ, p τ = ∫ ω, f ω * S.altDensity lam ρ τ ω ∂S.P}

/-! ## 6. The limiting best power -/

/-- The standard normal distribution function `Φ`. -/
noncomputable def normalCDF (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- The quantile `Φ⁻¹(b)`, used for `0 < b < 1`. -/
noncomputable def normalQuantile (b : ℝ) : ℝ := sInf {x : ℝ | b ≤ normalCDF x}

/-- The shift `s_λ(τ)`. It is `(ρ τ - ζ)_+` for `λ = 0` and `ρ τ` for `λ = ∞`. For `0 < λ < ∞` it is
the square root of `(2 / λ) ∫_0^1 E[(ρ τ |U_{λ x}| - ζ)_+²] dx`, where `U_y` is the difference of
two independent Poisson variables of mean `y / 2` each. -/
noncomputable def limitShift (ζ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ) (τ : ℝ≥0) : ℝ :=
  if lam = 0 then max (ρ * τ - ζ) 0
  else if lam = ⊤ then ρ * τ
  else √(2 / lam.toReal * ∫ x in (0 : ℝ)..1,
    ∫ a : ℕ × ℕ, max (ρ * τ * |(a.1 : ℝ) - (a.2 : ℝ)| - ζ) 0 ^ 2
      ∂((poissonMeasure (lam.toNNReal * x.toNNReal / 2)).prod
        (poissonMeasure (lam.toNNReal * x.toNNReal / 2))))

/-! ## 7. The compared theorems

Throughout, `0 < α < 1` and `0 < ζ`. A design has `m ≥ 1`, `n ≥ 2`, a nonempty Borel set of positive
magnitudes and a magnitude law with finite second moment. Statements about the Gaussian model hold
for every space `S : GaussianPaths`, and `gaussianPaths_exist` says that there is one. -/

/-- **The main theorem.** Fix `0 < α < 1` and `ζ > 0`.

(A) For every design, every `0 ≤ τ ≤ √h`, every allowed magnitude `r` and every test `φ` whose
expectation is at most `α` under every martingale law, the power of `φ` at `τ` is at most
`α + E min(1, ∑_t p_t(r))`, with the expectation taken under the alternative at `τ`. If the allowed
magnitudes are unbounded, then `β(τ) = α` for every `0 ≤ τ ≤ √h`.

(B) Along every sequence of designs with `m, n, h → ∞` and `n / 2^m → λ ∈ [0, ∞]`, if
`M_N / √(v_N min(n, h)) → ∞`, then `sup_{0 ≤ τ ≤ T} |β_N(τ) - α| → 0` for every finite `T ≥ 0`.

(C) Along every such sequence, if `M_N / √(v_N min(n, h)) → 0`, `ρ_N → ρ ∈ (0, 1)` and the
normalized squared magnitudes have negligible tails, then the closed sets of record power curves
converge in Hausdorff distance to the closed set of Gaussian power curves, and
`β_N(τ) → Φ(Φ⁻¹(α) + s_λ(τ))` for every fixed `τ ≥ 0`. -/
theorem marked_word_power.{u} (S : GaussianPaths.{u}) {α ζ : ℝ} (hα : 0 < α ∧ α < 1) (hζ : 0 < ζ) :
    ((∀ (d : WordDesign) (τ : ℝ≥0), (τ : ℝ) ≤ √d.h → ∀ r ∈ d.radii,
        ∀ φ : Record d.radii d.m d.n → ℝ, IsTest φ →
          (∀ Q : Measure (Record d.radii d.m d.n), IsMartingaleLaw Q → ∫ ω, φ ω ∂Q ≤ α) →
          power d.law φ τ ≤ α + ∫ ω, min 1 (∑ t : Fin d.n, crashFraction d.law τ r t ω)
            ∂alternativeLaw d.m d.n d.law τ) ∧
      ∀ d : WordDesign, supRadius d.radii = ⊤ → ∀ τ : ℝ≥0, (τ : ℝ) ≤ √d.h → d.beta α ζ τ = α) ∧
    (∀ (d : ℕ → WordDesign) (lam : ℝ≥0∞), IsRegime d lam →
      Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 ⊤) →
      ∀ T : ℝ≥0, Tendsto (fun N => ⨆ τ : Set.Icc (0 : ℝ≥0) T, |(d N).beta α ζ τ - α|) atTop
        (𝓝 0)) ∧
    ∀ (d : ℕ → WordDesign) (lam : ℝ≥0∞) (ρ : ℝ), IsRegime d lam →
      Tendsto (fun N => (d N).radiusRatio) atTop (𝓝 0) →
      0 < ρ → ρ < 1 → Tendsto (fun N => rho (d N).law) atTop (𝓝 ρ) → HasNegligibleTails d →
      Tendsto (fun N => curveHausdorff (closure ((d N).curves α ζ)) (closure (S.region α ζ lam ρ)))
          atTop (𝓝 0) ∧
        ∀ τ : ℝ≥0, Tendsto (fun N => (d N).beta α ζ τ) atTop
          (𝓝 (normalCDF (normalQuantile α + limitShift ζ lam ρ τ))) := by
  sorry

/-- **The conditional sign mean.** For every design, every `0 ≤ τ < √h` and every time `t`, almost
surely under the alternative at strength `τ`, `d_t = θ tanh(T_t artanh θ)` with
`θ = (τ / √h)^{1/2}`. Here `T_t` is the sum of the earlier signs that followed the current word. -/
theorem sign_drift_formula (d : WordDesign) (τ : ℝ≥0) (hτ : (τ : ℝ) < √d.h) (t : Fin d.n) :
    signDrift (m := d.m) d.law τ t =ᵐ[alternativeLaw d.m d.n d.law τ] fun ω =>
      √(τ / √d.h) * Real.tanh (wordScore t ω * Real.artanh √(τ / √d.h)) := by
  sorry

/-- **Record power curves are curves.** For every design, every `α` and every `ζ`, the power of each
level-`α` test, as a function of `τ ∈ [0, ∞)`, is a continuous function with values in `[0, 1]` and
belongs to `𝒜_N`. Every member of `𝒜_N` has values in `[0, 1]`. -/
theorem record_power_curves (d : WordDesign) (α ζ : ℝ) :
    d.curves α ζ ⊆ curveSpace ∧
      ∀ φ : Record d.radii d.m d.n → ℝ, IsLevelTest α ζ φ →
        ∃ p ∈ d.curves α ζ, ∀ τ, p τ = power d.law φ τ := by
  sorry

/-- A probability space with the required independent Brownian motions exists. -/
theorem gaussianPaths_exist : Nonempty GaussianPaths.{0} := by
  sorry

/-- **The Gaussian model is well defined.** Let `ζ > 0`, `λ ∈ [0, ∞]` and `0 < ρ < 1`. The clocks
satisfy `∑_j A_j(1) = 1`, and the sums `∑_j B_j(1)` and `∑_j C_j(1)` converge in mean square. For
simple fields `u` and `w` with `|u_j| ≤ c_j` the density `Z(u, w)` is integrable with mean one, and
so is every `L_τ` with `τ ≥ 0`. For every `α`, the power `τ ↦ E_G[f L_τ]` of each feasible `f` is a
continuous function with values in `[0, 1]` and belongs to `𝒜^G_{λ,ρ}`, and every member of
`𝒜^G_{λ,ρ}` has values in `[0, 1]`. -/
theorem gaussian_model_well_defined.{u} (S : GaussianPaths.{u}) {ζ : ℝ} (hζ : 0 < ζ) (lam : ℝ≥0∞)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    HasSum (fun j : Channel lam => (clock lam j.1 1 : ℝ)) 1 ∧
      (∀ a : Score, Summable fun j : Channel lam =>
        (S.memLp_two (a, j.1) (clock lam j.1 1)).toLp (S.W (a, j.1) (clock lam j.1 1))) ∧
      (∀ u w : SimpleField S lam, u.IsBounded ζ →
        Integrable (nullDensity u w) S.P ∧ ∫ ω, nullDensity u w ω ∂S.P = 1) ∧
      (∀ τ : ℝ≥0, Integrable (S.altDensity lam ρ τ) S.P ∧ ∫ ω, S.altDensity lam ρ τ ω ∂S.P = 1) ∧
      ∀ α : ℝ, S.region α ζ lam ρ ⊆ curveSpace ∧
        ∀ f : S.Ω → ℝ, S.IsFeasible α ζ lam f →
          ∃ p ∈ S.region α ζ lam ρ, ∀ τ, p τ = ∫ ω, f ω * S.altDensity lam ρ τ ω ∂S.P := by
  sorry

end ConditionalDriftTestPower
