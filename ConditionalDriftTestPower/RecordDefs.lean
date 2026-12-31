/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.RecordBasics
public import ConditionalDriftTestPower.FairRecord

/-!
# Scores and clocks of the record

The signed visit score `T_t`, its normalization `a_t = T_t / √h`, the channel selections, and the
regimes along a general filter.
-/

@[expose] public section

namespace ConditionalDriftTestPower

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {R : Set ℝ} {m n : ℕ}

/-- The law of the record with independent fair signs. -/
noncomputable abbrev fairLaw (m n : ℕ) (ν : Measure R) : Measure (Record R m n) :=
  alternativeLaw m n ν 0

/-- The words of length `ℓ` that start at positions `i` and `t` agree. -/
def Matches (s : ℕ → ℤˣ) (ℓ i t : ℕ) : Prop := ∀ k < ℓ, s (i + k) = s (t + k)

instance (s : ℕ → ℤˣ) (ℓ i t : ℕ) : Decidable (Matches s ℓ i t) :=
  inferInstanceAs (Decidable (∀ k < ℓ, s (i + k) = s (t + k)))

/-- The signed count of the earlier visits to the current word of length `ℓ`: the sum of the signs
that followed them. -/
def wordSum (s : ℕ → ℤˣ) (ℓ t : ℕ) : ℤ :=
  ∑ i ∈ Finset.range t, if Matches s ℓ i t then ((s (i + ℓ) : ℤˣ) : ℤ) else 0

/-- The normalized score `a_t = T_t / √h`. -/
noncomputable def score (ω : Record R m n) (t : ℕ) : ℝ :=
  (wordSum (lineSign ω) m t : ℝ) / √(pairClock m n)

/-- Channel `j` scores a visit with signed count `T` when `λ = ∞` or `|T| = j`. -/
def Sel (lam : ℝ≥0∞) (j : ℕ) (T : ℤ) : Prop := lam = ⊤ ∨ T.natAbs = j

open Classical in
/-- The score `a_{jt}` of channel `j`. -/
noncomputable def chanScore (lam : ℝ≥0∞) (j : ℕ) (ω : Record R m n) (t : ℕ) : ℝ :=
  if Sel lam j (wordSum (lineSign ω) m t) then score ω t else 0

/-- Record sizes along a filter: `m, n, h → ∞` and `n / 2^m → λ`. -/
structure ClockRegime {ι : Type*} (l : Filter ι) (m n : ι → ℕ) (lam : ℝ≥0∞) : Prop where
  words : Tendsto m l atTop
  length : Tendsto n l atTop
  clock : Tendsto (fun i => pairClock (m i) (n i)) l atTop
  density : Tendsto (fun i => (n i : ℝ≥0∞) / 2 ^ m i) l (𝓝 lam)

theorem ClockRegime.mono {ι : Type*} {l l' : Filter ι} {m n : ι → ℕ} {lam : ℝ≥0∞}
    (h : ClockRegime l m n lam) (hl : l' ≤ l) : ClockRegime l' m n lam :=
  ⟨h.words.mono_left hl, h.length.mono_left hl, h.clock.mono_left hl, h.density.mono_left hl⟩

end ConditionalDriftTestPower
