# Formalization status (`ConditionalDriftTestPower`)

**Open barriers: 0 of 5 compared theorems. External hypotheses: 0.**

All 5 compared theorems are proved in the library with no `sorry` and no `native_decide`.
`ConditionalDriftTestPower/Verify.lean` prints the axioms of 1462 theorems, these 5 included.
Each uses at most `propext`, `Classical.choice` and `Quot.sound`. `Challenge.lean` holds
placeholders for the proofs.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `marked_word_power` | proved | `MainTheorem` |
| 2 | `sign_drift_formula` | proved | `DriftFormula` |
| 3 | `record_power_curves` | proved | `RecordCurves` |
| 4 | `gaussianPaths_exist` | proved | `BrownianExistence` |
| 5 | `gaussian_model_well_defined` | proved | `ModelBasics` |

The hypotheses of each theorem are in `README.md` and `Challenge.lean`.

## Results that Mathlib lacks

The proof needs these facts. Mathlib v4.35.0 does not have them in the form used, so the library
proves them.

- `BrownianExistence.lean`: A Brownian motion with almost surely continuous paths exists, and so do
  countably many independent copies.
- `HedgeRep.lean`: Every square-integrable function of the paths is close in mean square to a
  constant plus an integral of a step field.
- `Hedge.lean`: For each feasible Gaussian test at level α some trading gain after costs, added to
  α, falls short of the test by an amount of arbitrarily small mean square.
- `Joint.lean`: For the record with fair signs, along sequences that satisfy the conditions
  `MagRegime` on the sizes and on the magnitude factors, the means of bounded continuous functions
  of finitely many of the statistics `recEval` converge to the corresponding means for the Gaussian
  paths.

## Limits of the result

Part (A) of `marked_word_power` holds for every design. Its other two parts are limits without a
rate. A ratio M_N/√(v_N min(n, h)) with a finite positive limit is not covered.
