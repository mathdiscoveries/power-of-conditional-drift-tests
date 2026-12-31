# How the Lean proof follows the written proof

This file goes through `proof.md` section by section. It names the library theorem for each step and
says where the Lean proof takes another route. The table at the end goes through the steps one by one
and marks each as proved or replaced. Files are in the folder `ConditionalDriftTestPower`. A
name such as `Clocks.lean: tendsto_totalClock` gives the file and the theorem.

Four choices hold throughout.

- **Limits.** The written proof passes to subsequences. Lean uses ultrafilters finer than the filter
  of the sequence.
- **Finite-dimensional limits.** The written proof shows weak convergence on path space. Tests are
  measurable functions of the paths, and every step needs only bounded continuous functions of
  finitely many path values. So Lean proves convergence of the means of such functions
  (`Densities.lean: MagRegime.tendsto_cyl`). It needs no tightness and no convergence of paths.
- **Bounded factors.** The price magnitudes may be unbounded. The statistics of the record are built
  from two bounded factors of the magnitude (`Factors.lean: factors`). The price factor is
  `R/√v_N` when this is at most `h^(1/8)`, and zero otherwise. The orthogonal factor is an affine
  function of the price factor, chosen so that its product with `R` has mean zero. So the truncation of Section 4 of the written proof is made once, before the limits of Section 3.
- **No truncation of the visit scores by a constant.** The written proof cuts the scores `T_t` at a
  level `J` or `K √(n/D)`. Lean bounds the sum of the fourth moments of the scores
  (`Clocks.lean: tendsto_fourth`, `eventually_min_mul_fourth_le`). The tests of Section 6 use a gate
  that sets the position to zero when the absolute score exceeds a height.

## The Brownian motions

The written proof takes standard Brownian motions as given. Mathlib defines Brownian motion but does
not contain a proof that one exists, so the library constructs it.

1. `GaussianIsometry.lean` builds, on an infinite product of standard normal variables, a linear
   isometry from a separable Hilbert space into `L²` whose values are centered Gaussian.
2. `PreBrownianExistence.lean` applies it to the indicators of `(0, t]`. This gives a process with
   the finite-dimensional laws of Brownian motion.
3. `DyadicLimit.lean` and `BrownianModification.lean` use the fourth moments of the increments on
   the dyadic grid to obtain a modification with almost surely continuous paths.
4. `BrownianExistence.lean` takes an infinite product of copies, one for each kind of process and
   each natural number, and proves `gaussianPaths_exist`.

## Part (A)

The Lean proof follows the written one. `Crash.lean` defines the crash law by its step densities. The
magnitude `r` may have probability zero under `ν_N`, so the densities are relative to the law
`(ν_N + δ_r)/2`. Lean proves the bound for every `τ ≥ 0`, with the strength capped at `√h`.

## Part (B)

The Lean proof uses the bound of Part (A) for one large allowed magnitude and the inequality
`∑ |a_t| ≤ √(min(n, h)) (1 + ∑ a_t²)` for the normalized scores `a_t = T_t/√h`. To pass from the fair
law to the alternatives it needs a uniform bound for the part of the likelihood above a level `K`. The
likelihood depends on the signs alone, so its law under the fair law does not depend on the magnitude
law. Lean therefore proves the bound for one fixed law on two magnitudes
(`NoPower.lean: integral_excess_eq`, `exists_excess_le`), where all limit theorems of the library
apply. No condition on the tails of `ν_N` or on `ρ_N` is used.

## Part (C)

`Factors.lean` turns the hypotheses of Part (C) into the three hypotheses of the general limit
theorems: the factors have the right limiting moments and bounds (`magRegime_factors`), simple tilts
by them give null laws (`calibrated_factors`), and trading at the actual price changes has vanishing
single gains (`tradable_factors`). `SharpLimit.lean` then gives the outer inclusion
(`exists_curve_limit`), the set limit (`setLim_record`), the limit of the best power
(`tendsto_bestPower`) and the statement of Part (C) (`sharp_limit`).

**Another route for the clocks.** For `n/D → 0` the written proof bounds covariances of pairs of
matches. Lean uses a recursion in the word length: a match of length `k + 1` is a match of length `k`
times one fresh fair bit (`ClocksLength.lean`). For `0 < λ < ∞` the written proof uses factorial
moments and the Efron-Stein inequality. Lean follows the average over all words of the cosines of the
visit table as the record grows. It satisfies a linear recursion with small noise, and Fourier
coefficients give the Skellam probabilities (`ClocksPsiRec.lean`, `ClocksPsi.lean`,
`ClocksSkellamFourier.lean`). For the total clock at positive density Lean compares `T_t²` with the
average of the squared table entries (`ClocksEst2.lean: ev_dense_total_le`). The written proof uses
independent sign sequences for the words when `λ = ∞`.

**Another route for the separating density in Section 5.** The written proof represents the
separating density as a continuous martingale. Lean needs no stochastic integral of a random field in
continuous time. It takes conditional expectations of the density along a fine finite grid and splits
each step into a linear part and a remainder. The coefficients of the linear parts, divided by the
current value and set to zero once a bound fails, satisfy the drift bound
(`HedgeCut.lean: abs_aa_le`). The integral of a `[0, 1]`-valued function against the density is at
most its integral against the exponential density of these coefficients plus a small error
(`HedgeCompare.lean: compare`). Feasibility against that density contradicts the separation
(`Hedge.lean: integral_le_of_separating`).

**Another solvency rule in Section 6.** The capital on the record starts at `α + 2η`, where `η`
bounds every single gain, and it stays fixed once it is below `η`. So it is nonnegative and its mean
under every null law is at most `α + 2η`. Under every null law the probability that the final
capital is below `η` is at most the mean of the negative part of `α` plus the gains of the strategy
without stops, divided by `η` (`Gains.lean: stop_le`). Lean needs no maximal inequality for the
Gaussian gains and no limit of the path of the capital.

## Table of the steps

The table lists the lemmas and separate arguments of `proof.md` in order. "Fair law" is the law `P_0`,
with independent fair signs and magnitudes of law `ν_N`. For records, an error that vanishes in mean
is one whose mean absolute value under the fair law tends to zero. "Proved" means that the named
theorems give the step. "Replaced" means that Lean does not state the written step in that form. The
row then says what the named theorems prove, which is what the later steps in Lean use.

### Conventions

| Written step | Status | Lean |
|---|---|---|
| The sign path has an explicit likelihood, power curves are continuous | proved | `RecordLaw.lean: power_eq_mixLik`, `integral_alternativeLaw`, `RecordCurves.lean: continuous_power`, `record_power_curves`. |
| `d_t = θ tanh(T_t artanh θ)` for `θ < 1` | proved | `DriftFormula.lean: sign_drift_formula`, almost surely under `P_τ`. |
| `d_t` is a function of the past signs and `\|d_t\| ≤ θ` | proved | `Kernels.lean: signDrift_ae` identifies `d_t` almost surely with an explicit function of the signs for every `0 ≤ θ ≤ 1`. `Likelihood.lean: abs_drift_le` bounds it. |

### Part (A)

| Written step | Status | Lean |
|---|---|---|
| The crash law is a martingale law | proved | `Crash.lean: isMartingaleLaw_crash`. |
| Domination and the bound for `E_{P_τ} φ` | proved | `Crash.lean: one_sub_prod_le`, `power_le_integral_crash`, `power_le_crash`, `power_le_crashFraction`. |
| The remark on total variation | proved | `Crash.lean: power_le_integral_crash`: for every measurable `φ` with values in `[0, 1]`, its mean under `P_τ` exceeds its mean under the crash law by at most `E_{P_τ} min(1, ∑ p_t)`. Indicators give the bound for events. |
| Infinite `M_N` | proved | `Crash.lean: beta_eq_of_unbounded`. |

### Section 1

| Written step | Status | Lean |
|---|---|---|
| Two words at distinct times agree with probability `1/D` | proved | `ClocksWords.lean: ev_match`. |
| Lemma 1 and (1.1), equality of several words | replaced | Not stated. The moments that it serves come from recursions for the table of signed visits: `ClocksWords.lean: ev_sum_tab_sq`, `ev_sum_tab_four`, `ClocksMoments.lean: ev_tT_sq_le`, `ev_tT_four_le`. |
| Lemma 2, first moments and (1.2) | replaced | `ClocksEst.lean: ev_sparse_total_le` and `ClocksEst2.lean: ev_dense_total_le` bound the mean absolute difference of `∑ T_t²` and `T(T-1)/(2D)`, and `Clocks.lean: tendsto_totalClock` gives the limit of `h⁻¹ ∑ T_t²` in mean. The bound `2nm²/D` for the difference of the means is not stated. |
| Lemma 3, the coincidence count | replaced | `ClocksLength.lean: ev_abs_sum_cnt_sub_le` bounds the mean absolute difference of the number of matching pairs and `T(T-1)/(2D)` by `8 √(T(T + m²)/D)`. The probabilities for two pairs are not stated, and the limit is used only inside the proof of the clocks. |
| Lemma 4, item 1 and item 2 | proved | `Clocks.lean: tendsto_chanClock`, in mean at each `x`. For `λ = 0` the only channel is `j = 1`. |
| Lemma 4, item 3 | proved | `Clocks.lean: tendsto_totalClock`, in mean at each `x`, for every `λ ∈ [0, ∞]`. |
| Lemma 4, the negligible tails | replaced | `Clocks.lean: tendsto_fourth` shows that `√h ∑ E a_t⁴ → 0` for the normalized scores, and `eventually_min_mul_fourth_le` that `min(n, h) ∑ E a_t⁴` is eventually at most `4000`. `ModelBasics.lean: hasSum_clock` shows that `∑ A_j(1) = 1`, and `WienerMass.lean: tsum_clockDensity` that for `0 < λ < ∞` the densities of the channel clocks sum to `2x`. Tails above a level `J` or `K √(n/D)` are not stated. |
| The convergence principle for nonnegative `F_N` | replaced | Not stated and not needed, because all clock limits are proved in mean directly. |
| Factorial moments, the variance bound, the case `λ = ∞` | replaced | `ClocksPsi.lean: ev_psi_sub_exp_le`, `ev_jnd_sub_skellam_le`, `ClocksFinal.lean: tendsto_ev_chan` for the channels at `0 < λ < ∞`, and `ClocksEst2.lean: ev_dense_total_le` for the total at `λ > 0`. |

### Section 2 and Part (B)

| Written step | Status | Lean |
|---|---|---|
| The likelihood ratio is `∏ (1 + d_t S_t)` | proved | `Likelihood.lean: mixLik_eq_prod_drift`, with `RecordLaw.lean: power_eq_mixLik`. |
| (2.1) | replaced | For `0 ≤ τ < √h`, almost surely under `P_τ`, `\|d_t\| ≤ τ \|a_t\|` and `\|d_t - τ a_t\| ≤ √h τ² \|a_t\|³` for the normalized scores `a_t`. `Likelihoods.lean: likStep_bounds` proves both bounds for the explicit function `likStep` of the signs, and `Likelihood.lean: drift_eq_likStep` with `Kernels.lean: signDrift_ae` identifies it with `d_t`. |
| Lemma 5, expansion and limit law | replaced | `Likelihoods.lean: MagRegime.follows_alternative`: under `MagRegime` and for `τ_N → τ`, the likelihood is eventually the exponential of a function that differs from `τ Y_N - τ²/2` by an error that vanishes in mean. Here `Y_N = ∑ S_t T_t/√h` is the statistic `none` of `Eval.lean: recEval`. `Densities.lean: MagRegime.tendsto_cyl` gives the joint limit of `Y_N` with finitely many other statistics, for the means of bounded continuous functions. Both are stated under `MagRegime`, which also contains conditions on the factors of the magnitudes. |
| Lemma 5, uniform integrability | proved | `NoPower.lean: exists_excess_le`: for `T` and `ε > 0` there is `K` such that eventually, for all `τ ≤ T`, the part of the likelihood above `K` has mean at most `ε`. It holds for every sequence of designs with `m, n, h → ∞` and `n/D → λ`. |
| Part (B), a large allowed magnitude | proved | `Crash.lean: exists_radius`. |
| Part (B), the size of `∑ \|d_t\|` | proved | `NoPower.lean: sum_abs_score_le`, `Clocks.lean: tendsto_totalClock`. |
| Part (B), conclusion | proved | `NoPower.lean: no_power_beyond`. |

### Section 3

| Written step | Status | Lean |
|---|---|---|
| The pair `(x̂_t, ê_t)` with mean zero, variance one and covariance zero | replaced | `Factors.lean: calibrated_factors`, `magRegime_factors`. The two bounded factors have limiting second moments one and limiting mean product zero. The limits of their means are `ρ` and `σ`. |
| The weights `a_{j,t}` and (3.1) | replaced | `Clocks.lean: tendsto_chanClock` and `Eval.lean: tendsto_overlap` give the limits without a truncation of the scores. For `λ = ∞` the single channel uses every visit. |
| Lemma 6, the weak law | replaced | For the bounded factors, `Increments.lean: integral_even_sub_sq` bounds the mean square of the centered sum by fourth moments, and `Small.lean: MagRegime.small_variance` gives the limits of the conditional variances. `Factors.lean: tendsto_cutMass` shows that the mean square of the part of `R/√v_N` up to the cutoff tends to one, so the part above the cutoff vanishes in mean square. It assumes `IsRegime`, which sends the cutoff to infinity, and the tail condition on `R²/v_N`. |
| Lemma 7, convergence of the score processes and the likelihoods | replaced | `Densities.lean: MagRegime.tendsto_cyl`, from `Joint.lean: MagRegime.tendsto_cyl_seq`, which uses `Increments.lean: abs_integral_cos_sub_le`: under `MagRegime` the means of bounded continuous functions of finitely many statistics under the fair law converge to the Gaussian means. For the likelihoods, `Likelihoods.lean: MagRegime.follows_alternative` gives the approximation described at Lemma 5. Convergence in `D[0, 1]` is not stated. |

### Section 4

| Written step | Status | Lean |
|---|---|---|
| Proposition 8 | proved | `SharpLimit.lean: exists_curve_limit`, along ultrafilters, in the topology of locally uniform convergence. |
| Power along `τ_N → τ` | proved | `Outer.lean: exists_region_limit`. In place of a joint limit of the paths and the test, `GaussRegion.lean: exists_region_of_moments` finds a feasible Gaussian test with the limiting means. |
| The tilted laws `Q_N` are null laws | proved | `Outer.lean: isNullLaw_blocks`, for `ζ ≥ 0`, calibrated bounded measurable factors, and disjoint blocks such that the declared bound of each price block, which bounds the absolute value of its coefficient, is at most the bound `c_j` of its channel. The tilts are gated to zero at large scores, and all their increments must be at most `1/2` in absolute value. |
| `log Z_N` and its limit | replaced | `Outer.lean: exists_null_likelihood`: the log density of the null law differs, by an error that vanishes in mean, from a continuous function of finitely many statistics, and the same function gives `log Z(u, w)` on the Gaussian side. |
| Uniform integrability of `Z_N` and passage to the limit | replaced | `Densities.lean: Follows.approx`, `GaussRegion.lean: integral_momentFun`. The likelihood is close in mean to a truncated function of finitely many statistics. |

### Section 5

| Written step | Status | Lean |
|---|---|---|
| Proposition 9 | proved | `Hedge.lean: exists_hedge`: for a feasible test `f` and `ε > 0` some simple field has gain `Γ` after costs such that the positive part of `f - α - Γ` has mean square at most `ε`. With `Y = min(f, α + Γ)` this is the written statement. |
| The cone and the separating `g ≥ 0` | proved | `HedgeCone.lean: hedge_or_separate`, `HedgeDual.lean: hedge_or_density`, which also makes the density bounded below by a positive constant and of mean one. |
| Martingale representation | replaced | `HedgeRep.lean: rep_dense`: every square-integrable function of the paths is approximated in mean square by a constant plus the integral of a step field. Exact representation is not stated. |
| The bound `\|u_j\| ≤ c_j` for the relative fields | replaced | `HedgeFeasible.lean: drift_ext`, `HedgeCoef.lean: abs_coef_le_of_drift` and `HedgeCut.lean: abs_aa_le` give it for the coefficients on a finite grid. |
| Stopping, Novikov's condition, Scheffé's lemma | replaced | `HedgeCompare.lean: prob_compl`, `compare` bound the error of the exponential densities on a grid. `HedgeFeasible.lean: feasible_dens` extends the size constraint to coefficients that are bounded functions of the past. `Hedge.lean: integral_le_of_separating` gives `E[f g] ≤ α`. |

### Section 6

| Written step | Status | Lean |
|---|---|---|
| The approximating function `G_0` | proved | `Hedge.lean: exists_cylinder`. |
| Gaussian capital and Doob's inequality | replaced | Not stated. A bound for the mean of the negative part of `α + blockLin - blockCost` in the Gaussian model holds eventually, up to any `ε > 0`, on the fair record (`Recipes.lean: MagRegime.eventually_loss_le`, at the final time). `GainLimit.lean: MagRegime.small_gain` compares `blockLin - blockCost` with the gains without stops. |
| Supermartingale under every null law | proved | `Gains.lean: integral_trade_le`, for the proposed gain weighted by any nonnegative bounded function of the past, and `integral_capital_le` for the capital. |
| The largest loss vanishes | replaced | `Gains.lean: abs_gain_le` bounds a single gain by the gate height and the largest magnitude. `Factors.lean: tradable_factors` shows that the bound tends to zero when `M_N/√(v_N min(n, h)) → 0`, for a gate height that depends on this ratio. The bounds in terms of `K_N` and `q_N` are not stated. |
| The stopped capital and the test | replaced | `Gains.lean: capital_nonneg`, `capital_frozen`, `Recipes.lean: exists_recipe`. The test is `α/(α + 2η)` times the minimum of the cylinder function on the record and the final capital, with the solvency rule described above. It is zero for the designs at which a single gain could exceed `η`, which are finitely many. It has level `α` for every design of the sequence. |
| Limit of the costs and gains | replaced | `GainLimit.lean: small_cost`, `MagRegime.small_gain`, at the final time and without stops. The errors vanish in mean. The path of the capital is not treated. |
| The probability of a stop | replaced | `Gains.lean: stop_le`: under every null law, `η` times the probability that the final capital is below `η` is at most the mean of the negative part of `α` plus the gains without stops. It assumes that no single gain exceeds `η` in absolute value. |
| Proposition 10, the error bound | replaced | `Recipes.lean: exists_tests`: for a Gaussian curve, `T` and `e > 0` there are level-`α` tests such that for each `τ ≤ T` the power at `τ` is eventually within `e` of the curve. The uniform statement over `τ ≤ T` is part of `SharpLimit.lean: setLim_record`, whose limit is in the topology of locally uniform convergence. The explicit constant is not stated. |

### Section 7

| Written step | Status | Lean |
|---|---|---|
| Compactness of the Gaussian set | proved | `GaussRegion.lean: isCompact_region`. |
| Hausdorff convergence | proved | `SharpLimit.lean: setLim_record`, `SetLimit.lean: SetLim.within`, `tendsto_curveHausdorff_iff`, `SharpLimit.lean: Within.closure_left`, `sharp_limit`. |
| `β_N(τ)` converges to the Gaussian supremum | proved | `SharpLimit.lean: tendsto_bestPower`. |
| Envelope, upper bound | proved | `FiltersEnvelope.lean: size_nullField`, `FiltersNP.lean: neyman_pearson`, `Filters.lean: region_le_envelope`. |
| Envelope, attainment | proved | `FiltersEnvelope.lean: residual_filter`, `Filters.lean: filter_size_and_power`, `exists_region_eq_envelope`, which includes shift zero. |
| The value of `s` | proved | `Filters.lean: driftShift_sq_zero`, `driftShift_sq_top`, `driftShift_sq_interior`, `SharpLimit.lean: driftShift_eq_limitShift`. |

### Remarks

| Written step | Status | Lean |
|---|---|---|
| Remark 1, the quadratic loss | replaced | It is part of the bound for a single gain, `Gains.lean: abs_gain_le`, which `Factors.lean: tradable_factors` shows to vanish. The two rates are not stated. |
| Remark 2, the weak law without fourth moments of `R` | proved | `GainLimit.lean: MagRegime.small_gain` includes the factor `(1 + X_t²/v_N)/2` of the cost. `Factors.lean: tradable_factors` and `magRegime_factors` supply its hypotheses from those of Part (C), which concern second moments of `R` only. |
| Remark 3, the case `n ≪ h` | replaced | Lean uses the bound `Clocks.lean: eventually_min_mul_fourth_le` for the fourth moments of the scores in place of a truncation at `K_N √(n/D)`. |

The finite checks of `verify.py` support no step and have no counterpart in Lean.
