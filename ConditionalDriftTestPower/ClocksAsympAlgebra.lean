/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ConditionalDriftTestPower.ClocksAsympBasic

/-!
# Normal forms of the explicit clock bounds

For reals `N, D > 0` and `M ≥ 0`, standing for `n`, `2^m` and `m`, the fourth-moment bound times
`8 D √D / N³`, and each other explicit bound times `4 D / N²`, is written in a form whose limit can
be read off in the regimes where the bound is used.
-/

@[expose] public section

namespace ConditionalDriftTestPower.Clocks.Asymp

variable {N D M : ℝ}

/-- The term `N · 2 (M √N / D)`. -/
theorem root_term_eq (hN : 0 < N) (hD : 0 < D) :
    N * (2 * (M * √N / D)) * (4 * D / N ^ 2) = 8 * (M / √N) := by
  have hs : 0 < √N := Real.sqrt_pos.2 hN
  have h2 : √N ^ 2 = N := Real.sq_sqrt hN.le
  field_simp
  rw [h2]
  ring

theorem fourth_eq (hN : 0 < N) (hD : 0 < D) :
    N * (8 * ((N + 12 * N * (N + M ^ 2) / D) / D) + 8 * M ^ 4 / D) *
        (8 * (D * √D) / N ^ 3) =
      64 * (√D / N) + 768 * (1 / √D + M ^ 2 / N * (1 / √D)) + 64 * (M ^ 4 / N * (√D / N)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ D = s ^ 2 :=
    ⟨√D, Real.sqrt_pos.2 hD, (Real.sq_sqrt hD.le).symm⟩
  rw [Real.sqrt_sq hs.le]
  field_simp
  ring

theorem early_eq (hN : 0 < N) (hD : 0 < D) :
    √N * (2 * (√N + M ^ 2) / D) * (4 * D / N ^ 2) =
      8 * (1 / N + M ^ 2 / N * (1 / √N)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ N = s ^ 2 :=
    ⟨√N, Real.sqrt_pos.2 hN, (Real.sq_sqrt hN.le).symm⟩
  rw [Real.sqrt_sq hs.le]
  field_simp
  ring

theorem cost_eq (hN : 0 < N) (hD : 0 < D) :
    N * √(2 * (N + M ^ 2) / D) * (4 * D / N ^ 2) = 4 * √(2 * (D / N) * (1 + M ^ 2 / N)) := by
  have h : √(2 * (N + M ^ 2) / D) * (D / N) = √(2 * (D / N) * (1 + M ^ 2 / N)) :=
    sqrt_mul_eq (by positivity) (by field_simp)
  rw [← h]
  field_simp

theorem sparse_root_eq (hN : 0 < N) (hD : 0 < D) :
    8 * √(N * (N + M ^ 2)) / √D * (4 * D / N ^ 2) = 32 * (√D / N * √(1 + M ^ 2 / N)) := by
  have h : √(N * (N + M ^ 2)) * (1 / N) = √(1 + M ^ 2 / N) :=
    sqrt_mul_eq (by positivity) (by field_simp)
  rw [← h]
  have hs : 0 < √D := Real.sqrt_pos.2 hD
  have h2 : √D ^ 2 = D := Real.sq_sqrt hD.le
  field_simp
  rw [h2]
  ring

theorem sparse_total_eq (hN : 0 < N) (hD : 0 < D) :
    (N * (2 * (M * √N / D) + M ^ 2 / D + N ^ 2 / D ^ 2 + M / D) +
        8 * √(N * (N + M ^ 2)) / √D) * (4 * D / N ^ 2) =
      8 * (M / √N) + 4 * (M ^ 2 / N) + 4 * (N / D) + 4 * (M / N) +
        32 * (√D / N * √(1 + M ^ 2 / N)) := by
  rw [← root_term_eq (M := M) hN hD, ← sparse_root_eq (M := M) hN hD]
  field_simp

theorem sparse_chan_eq (hN : 0 < N) (hD : 0 < D) :
    N * (M / D + 2 * (N ^ 2 / D ^ 2) + (2 * (M * √N / D) + M ^ 2 / D)) * (4 * D / N ^ 2) =
      4 * (M / N) + 8 * (N / D) + 8 * (M / √N) + 4 * (M ^ 2 / N) := by
  rw [← root_term_eq (M := M) hN hD]
  field_simp
  ring

theorem dense_root_eq (hN : 0 < N) (hD : 0 < D) :
    √(2 * M * (N * (4 * ((N + 12 * N * (N + M ^ 2) / D) / D)))) * (4 * D / N ^ 2) =
      4 * √(8 * (M / N * (D / N) + 12 * (M / N + M ^ 3 / N * (1 / N)))) := by
  have h : √(2 * M * (N * (4 * ((N + 12 * N * (N + M ^ 2) / D) / D)))) * (D / N ^ 2) =
      √(8 * (M / N * (D / N) + 12 * (M / N + M ^ 3 / N * (1 / N)))) :=
    sqrt_mul_eq (by positivity) (by field_simp; ring)
  rw [← h]
  ring

theorem dense_drift_eq (hN : 0 < N) (hD : 0 < D) :
    N * √(8 * (N * (2 * (N + M ^ 2) / D))) / D * (4 * D / N ^ 2) =
      16 * √(1 / D * (1 + M ^ 2 / N)) := by
  have h : √(8 * (N * (2 * (N + M ^ 2) / D))) * (1 / (4 * N)) = √(1 / D * (1 + M ^ 2 / N)) :=
    sqrt_mul_eq (by positivity) (by field_simp; ring)
  rw [← h]
  field_simp
  ring

theorem dense_total_eq (hN : 0 < N) (hD : 0 < D) :
    (N * (2 * (M * √N / D) + M ^ 2 / D) +
        √(2 * M * (N * (4 * ((N + 12 * N * (N + M ^ 2) / D) / D)))) +
        N * √(8 * (N * (2 * (N + M ^ 2) / D))) / D + N * M / D) * (4 * D / N ^ 2) =
      8 * (M / √N) + 4 * (M ^ 2 / N) +
        4 * √(8 * (M / N * (D / N) + 12 * (M / N + M ^ 3 / N * (1 / N)))) +
        16 * √(1 / D * (1 + M ^ 2 / N)) + 4 * (M / N) := by
  rw [← root_term_eq (M := M) hN hD, ← dense_root_eq hN hD, ← dense_drift_eq hN hD]
  have h1 : 4 * (M ^ 2 / N) = N * (M ^ 2 / D) * (4 * D / N ^ 2) := by field_simp
  have h2 : 4 * (M / N) = N * M / D * (4 * D / N ^ 2) := by field_simp
  rw [h1, h2]
  ring

theorem chan_eq (hN : 0 < N) (hD : 0 < D) :
    (N * M / D + √(2 * M * N) + N * (40 * (M * N / D ^ 2 + √(M * N) / D))) * (4 * D / N ^ 2) =
      4 * (M / N) + 4 * (D / N * √(2 * (M / N))) + 160 * (M / D + √(M / N)) := by
  rw [← sqrt_mul_eq (X := 2 * M * N) (Y := 2 * (M / N)) (c := 1 / N) (by positivity)
    (by field_simp), ← sqrt_mul_eq (X := M * N) (Y := M / N) (c := 1 / N) (by positivity)
    (by field_simp)]
  field_simp
  ring

end ConditionalDriftTestPower.Clocks.Asymp
