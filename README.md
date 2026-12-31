# Power of conditional drift tests (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A record of price changes is tested against the null hypothesis that every conditional mean is small
relative to the conditional root mean square. The null laws may use large price moves that never
occur under the alternative. Fix 0 < α < 1 and ζ > 0. Let m, n and h tend to infinity with
n/2^m → λ ∈ [0, ∞]. Write q_N = M_N/√(v_N min(n, h)), where M_N is the supremum of the
allowed magnitudes and v_N is the alternative second moment.

If q_N → ∞, best power tends to α uniformly on every bounded interval of strengths τ ≥ 0.
If q_N → 0, ρ_N → ρ ∈ (0, 1) and the normalized squares R²/v_N have negligible tails, the
closed sets of power curves converge in Hausdorff distance to the closed Gaussian region
described below. The signal still matters. For instance, when λ = 0 in this second limit,
best power tends to α for ρτ ≤ ζ and exceeds α in the limit for ρτ > ζ at fixed τ ≥ 0.
A finite positive limit of q_N is untreated.

## The model

- **Design.** Integers m ≥ 1 and n ≥ 2, a nonempty Borel set of allowed magnitudes in (0, ∞),
  bounded or not, with supremum M_N, and a law ν_N on this set with finite second moment v_N. The
  law need not charge every allowed magnitude. Put h = n(n - 1)/2^(m+1) and ρ_N = E R/√v_N.
- **Record.** m initial signs and then n price changes X_t = S_t R_t, with S_t = ±1 and R_t an
  allowed magnitude. The past at time t consists of the initial signs and the earlier price changes.
- **Null laws.** All laws of the record with finite E X_t² such that at every time, almost surely,
  |E(X_t | past)| ≤ (ζ/√h) √(E(X_t² | past)). A martingale law has conditional mean zero at every
  time. A level-α test is a measurable function of the record with values in [0, 1] whose mean is at
  most α under every null law.
- **Alternative of strength τ.** Each of the 2^m words of m signs has a fair hidden sign. The next
  sign is the hidden sign of the current word times a noise of mean (min(τ, √h)/√h)^(1/2). The
  initial signs are fair and each magnitude has law ν_N. All initial signs, hidden signs, noises and
  magnitudes are independent. d_t is the conditional mean of S_t given the past, and β_N(τ) is the
  best power of a level-α test at τ.
- **Gaussian path model.** Independent Brownian motions B_j and C_j run at explicit clocks A_j that
  depend on λ. The null drift of B_j is bounded by c_j and may depend on the past, and the drift of
  C_j has no common bound. For 0 < λ < ∞ there is one channel for each j ≥ 1 and c_j = ζ/j. For λ =
  0 and λ = ∞ there is one channel, with c_1 = ζ and c_1 = 0.

## Compared theorems

All 5 theorems of `Challenge.lean` are proved and exported in `Solution.lean`. `comparator.json`
lists them. No published result is assumed as a hypothesis. Names have the prefix
`ConditionalDriftTestPower.`

1. `marked_word_power`. Fix 0 < α < 1 and ζ > 0. (A) For every design with m ≥ 1 and n ≥ 2, every 0
   ≤ τ ≤ √h, every allowed magnitude r and every measurable φ with values in [0, 1] and mean at most
   α under every martingale law, the mean of φ under the alternative at τ is at most α + E min(1, ∑
   p_t(r)), with E under the same law and p_t(r) = ρ_N √v_N |d_t| / (r + ρ_N √v_N |d_t|). If the
   allowed magnitudes are unbounded, the best power is α for every 0 ≤ τ ≤ √h. (B) Along every
   sequence of designs with m, n, h → ∞ and n/2^m → λ ∈ [0, ∞], if M_N/√(v_N min(n, h)) → ∞, then
   the supremum over 0 ≤ τ ≤ T of |β_N(τ) - α| tends to 0 for every finite T ≥ 0. (C) Along every such
   sequence, if M_N/√(v_N min(n, h)) → 0, ρ_N → ρ ∈ (0, 1) and the limit as K → ∞ of limsup_N
   E[(R²/v_N) 1{R² > K v_N}] is 0, then the closed sets of record power curves converge in Hausdorff
   distance to the closed set of Gaussian power curves, and β_N(τ) → Φ(Φ⁻¹(α) + s_λ(τ)) for every fixed τ
   ≥ 0. Here s_0(τ) = (ρτ - ζ)_+, s_∞(τ) = ρτ, and for 0 < λ < ∞, s_λ(τ) ≥ 0 satisfies s_λ(τ)² = (2/λ)
   ∫₀¹ E[(ρτ|U_(λx)| - ζ)_+²] dx, where U_y is the difference of two independent Poisson variables of
   mean y/2 each.
2. `sign_drift_formula`. For every design, every 0 ≤ τ < √h and every time t, almost surely under
   the alternative at τ, the conditional mean of the next sign given the past is θ tanh(T_t artanh
   θ), where θ = (τ/√h)^(1/2) and T_t is the sum of the earlier signs that followed the current
   word.
3. `record_power_curves`. For every design, every real α and every real ζ, the power of each level-α
   test is a continuous function of τ ∈ [0, ∞) that belongs to the set of record power curves, and
   every member of this set has values in [0, 1].
4. `gaussianPaths_exist`. There is a probability space with independent standard Brownian motions,
   one for each of the two kinds of process and each natural number.
5. `gaussian_model_well_defined`. Let ζ > 0, λ ∈ [0, ∞] and 0 < ρ < 1. The clocks satisfy ∑ A_j(1) =
   1, the sums of B_j(1) and of C_j(1) over the channels converge in mean square, Z(u, w) is
   integrable with mean one for all simple fields u and w with |u_j| ≤ c_j, and every L_τ with τ ≥ 0
   is integrable with mean one. A simple field has finitely many channels and a finite deterministic
   partition of [0, 1], and its coefficients are bounded continuous functions of finitely many path
   values up to the left endpoint of each interval. For every real α, the power of each feasible
   Gaussian test is a continuous function of τ ∈ [0, ∞) that belongs to the set of Gaussian power
   curves, and every member of this set has values in [0, 1].

## Limits of the result

The search log `sources/litsearch.md` is headed “Tests of approximate price efficiency lose all power
when crash sizes pass a sharp threshold”. No sharp threshold is claimed here, because no limit is
proved for sequences where M_N/√(v_N min(n, h)) has a finite positive limit.
Part (A) holds for every design. Parts (B) and (C) are limits without a rate, and they say nothing
about a ratio M_N/√(v_N min(n, h)) with a finite positive limit. Part (C) needs the tail condition
on R²/v_N and a limit of ρ_N strictly between 0 and 1. The theorems are statements about this model
and not about traded prices.

## Layout

- `Challenge.lean`: The definitions and the 5 statements, with placeholders for the proofs. It
  imports only Mathlib.
- `Solution.lean`: The same statements, proved by the library.
- `ConditionalDriftTestPower/Defs.lean`: The definitions, with the same text as in
  `Challenge.lean`.
- `ConditionalDriftTestPower/MainTheorem.lean`: The proof of `marked_word_power` from its
  three parts, which are in `Crash.lean`, `NoPower.lean` and `SharpLimit.lean`.
- `ConditionalDriftTestPower/DriftFormula.lean`, `RecordCurves.lean`,
  `BrownianExistence.lean`, `ModelBasics.lean`: The proofs of the other 4 compared theorems.
- `ConditionalDriftTestPower/Clocks*.lean`: The clocks of the record with fair signs.
- `ConditionalDriftTestPower/Factors.lean`: Two bounded factors of the magnitudes, and the
  conditions under which one can trade.
- `ConditionalDriftTestPower/Joint.lean`, `Likelihoods.lean`, `Outer.lean`: Limits of the
  record statistics, of the likelihoods and of the power of level tests.
- `ConditionalDriftTestPower/StepDensity*.lean`, `Hedge*.lean`: Exponential densities, and
  trading gains that, added to α, fall short of a feasible Gaussian test by an amount of arbitrarily
  small mean square.
- `ConditionalDriftTestPower/Gains.lean`, `GainLimit.lean`, `Recipes.lean`: Tests of level α
  on the record.
- `ConditionalDriftTestPower/Filters*.lean`: Deterministic filters and the best Gaussian
  power at one strength.
- `ConditionalDriftTestPower/Sanity.lean`: 145 public theorems that test the definitions and
  give witnesses for the hypotheses.
- `ConditionalDriftTestPower/Verify.lean`: Prints the axioms of 1462 theorems. Each of them
  uses at most `propext`, `Classical.choice` and `Quot.sound`.
- `sources/lean-proof.md`: How the Lean proof follows the written proof, step by step.

Only `Challenge.lean` contains `sorry`. The package uses no `native_decide`.

## Prior work

The comparisons draw on the search log in `sources/litsearch.md` and the two articles listed last. Each of the first
two sources below implies the case of unbounded magnitudes in Part (A). The next restates the
theorem of the second. The last gives two limiting cases of a step in Part (C). The others treat
related problems.

- Eugenio Clerico, *[Sequential testing of conditionally constrained
  hypotheses](https://arxiv.org/abs/2606.06769)*. For tests of a conditional mean constraint, every
  e-process is dominated by a predictable product of one-step e-variables. The search log derives
  from its Theorem 1 the equality β = α for unbounded magnitudes in Part (A). The bound for finite
  magnitudes and the limits are not treated there.
- R. R. Bahadur, L. J. Savage, *[The Nonexistence of Certain Statistical Procedures in Nonparametric
  Problems](https://doi.org/10.1214/aoms/1177728077)* ([archived Project Euclid
  PDF](https://web.archive.org/web/20231115155435id_/https://projecteuclid.org/journals/annals-of-mathematical-statistics/volume-27/issue-4/The-Nonexistence-of-Certain-Statistical-Procedures-in-Nonparametric-Problems/10.1214/aoms/1177728077.pdf)).
  For independent observations, no bounded test can separate means over large convex families of
  laws. Applied one step at a time, this gives the equality β = α for unbounded magnitudes in Part
  (A). The bound for finite magnitudes and the limits do not follow from it. The article was not
  opened for this comparison; its theorem is taken from the next text.
- Marinho Bertanha, Marcelo J. Moreira, *[Impossible Inference in Econometrics: Theory and
  Applications](https://arxiv.org/abs/1612.02024)*. Restates the theorem as density of the null
  hypothesis in total variation.
- Joseph P. Romano, *[On Non-parametric Testing, the Uniform Behaviour of the t-test, and Related
  Problems](https://doi.org/10.1111/j.1467-9469.2004.00407.x)*. Extensions of nonparametric
  impossibility results, and uniform rejection probabilities of the t-test under an integrability
  condition.
- William S. Krasker, *[The 'Peso Problem' in Testing the Efficiency of Forward Exchange
  Markets](https://doi.org/10.1016/0304-3932(80)90031-8)*. Standard tests of forward market
  efficiency can be invalid when large price moves are rare.
- Ian Waudby-Smith, Aaditya Ramdas, *[Estimating means of bounded random variables by
  betting](https://arxiv.org/abs/2010.09686)*. Confidence sequences for bounded observations with a
  fixed conditional mean, from betting martingales.
- Keisuke Hirano, Jack R. Porter, *[Asymptotic Representations for Sequential Decisions, Adaptive
  Experiments, and Batched Bandits](https://arxiv.org/abs/2302.03117)*. Limit distributions for
  adaptive designs chosen by the experimenter. A null hypothesis with a drift chosen by nature is
  not treated there.
- Xu Kuang, Stefan Wager, *[Weak Signal Asymptotics for Sequentially Randomized
  Experiments](https://arxiv.org/abs/2101.09855)* (arXiv, 2021). Diffusion limits for sequentially randomized
  experiments.
- Chuanfeng Sun, Shaolin Ji, *[A generalized Neyman-Pearson lemma for sublinear
  expectations](https://arxiv.org/abs/1605.05094)*. A Neyman-Pearson lemma for families of
  probability measures.
- Helmut Rieder, *[Neighborhoods as Nuisance Parameters? Robustness vs.
  Semiparametrics](https://arxiv.org/abs/1412.1711)*. Asymptotic power against local neighbourhoods
  by projection on convex sets of tangents, for independent observations.
- Eugenio Clerico, *[Optimal e-value testing for properly constrained
  hypotheses](https://arxiv.org/abs/2412.21125)* (arXiv, 2024). Optimal sets of one-step e-variables under
  finitely many constraints.
- Peter C. B. Phillips, Sainan Jin, *[Testing the Martingale
  Hypothesis](https://cowles.yale.edu/sites/default/files/2022-08/d1912.pdf)*. Limit theory of
  selected statistics for the martingale hypothesis with a shrinking drift.
- Xavier Brouty, Matthieu Garcin, *[A statistical test of market efficiency based on information
  theory](https://arxiv.org/abs/2208.11976)*. An entropy test of the efficient market hypothesis.
- Andrey Shternshis, Stefano Marmi, *[Price predictability at ultra-high frequency: Entropy-based
  randomness test](https://arxiv.org/abs/2312.16637)*. An entropy test of the predictability of
  price sequences.
- Silvia Onofri, Andrey Shternshis, Stefano Marmi, *[Entropy and Randomness of Financial Time
  Series: Models, Tests, Applications](https://arxiv.org/abs/2612.36754)*. A survey of entropy
  measures and tests of randomness for financial time series.
- Geoffrey Wolfer, Aryeh Kontorovich, *[Minimax Testing of Identity to a Reference Ergodic Markov
  Chain](https://arxiv.org/abs/1902.00080)*. Sample complexity for testing a single Markov chain.
- Sivaraman Balakrishnan, Larry Wasserman, *[Hypothesis Testing For Densities and High-Dimensional
  Multinomials: Sharp Local Minimax Rates](https://arxiv.org/abs/1706.10003)*. Local minimax rates
  for goodness of fit.
- Greg Fields, Tara Javidi, Shubhanshu Shekhar, *[Sequential One-Sided Hypothesis Testing of Markov
  Chains](https://arxiv.org/abs/2501.13187)*. Sequential tests against a known Markov chain.
- Ery Arias-Castro, Meng Wang, *[The Sparse Poisson Means Model](https://arxiv.org/abs/1505.01247)*.
  Detection boundaries for sparse Poisson mixtures.
- Lucas Fievet, Didier Sornette, *[Decision trees unearth return sign correlation in the S&P
  500](https://arxiv.org/abs/1610.03724)*. An empirical study of return signs that depend on past
  patterns.
- Aaditya Ramdas, *[Truthful and Admissible Principal--Agent Testing with Nuisance
  Parameters](https://arxiv.org/abs/2610.41283)*. Contracts built from e-values that reward honest
  reports, with nuisance parameters.
- Arun Kumar Kuchibhotla, *[Fundamental Limits and Surprises in Statistical Inference for
  Mean](https://arxiv.org/abs/2612.00728)*. Limits for the width of confidence intervals for a mean,
  for independent observations.
- Yixuan Fan, Zhanyi Jiao, Ruodu Wang, *[Testing mean and variance by
  e-processes](https://arxiv.org/abs/2301.12480)*. E-values and p-values for hypotheses that specify
  the conditional mean and variance.
- Eugenio Clerico, *[On the optimality of coin-betting for mean
  estimation](https://arxiv.org/abs/2412.02640)* (arXiv, 2024). All admissible e-variables and e-processes for the
  mean of a bounded variable.
- Eric Benhamou, Jean-Jacques Ohana, Beatrice Guez, Ethan Setrouk, Chamyl Saadi, Thomas Jacquot,
  *[Can We Stop the Backtest Yet? Anytime-Valid Promotion Tests for Adaptive Financial Research
  Agents](https://arxiv.org/abs/2611.03384)*. Error control for trading rules that are created and
  tested over time.
- Abhik Rana, Sarvesh Ravichandran Iyer, Vikas Deep, Sandeep Juneja, *[Optimal Rate Confidence
  Interval for Heavy-Tailed Means](https://arxiv.org/abs/2611.36050)*. Confidence intervals for a
  mean from independent observations with a known moment bound.
- Elise Coudin, Jean-Marie Dufour, *[Finite and large sample distribution-free inference in linear
  median regressions under heteroskedasticity and nonlinear dependence of unknown
  form](https://www.tse-fr.eu/sites/default/files/medias/doc/conf/jjl/papers/7coudin.pdf)*.
  Sign-based inference in median regression, under a condition on conditional medians.
- Rémy Degenne, David Ledvinka, Etienne Marion, Peter Pfaffelhuber, *[Formalization of Brownian
  motion in Lean](https://arxiv.org/abs/2511.20118)*. An independent construction of Brownian motion
  in Lean. No code is shared.
- Nicolás Álvarez, Verónica Becher, Martín Mereb, *[Poisson generic sequences](https://arxiv.org/abs/2202.01632)*. Theorem 1 gives the Peres and Weiss Poisson limit for a uniformly sampled word. Here the word is the current one and earlier visits are counted separately by the sign they emitted.
- Jakša Cvitanić, Ioannis Karatzas, *[Generalized Neyman-Pearson lemma via convex duality](https://doi.org/10.2307/3318603)*. Examples 5.2 and 5.3 treat Brownian drifts. After matching the nuisance drift, the separated unit-clock cutoff in Example 5.3 gives the best Gaussian power at λ = 0 when ρτ > ζ and at λ = ∞ when ρτ > 0. The theorems `region_le_envelope` and `exists_region_eq_envelope` extend this step of Part (C) of `marked_word_power`: for 0 < α < 1, ζ ≥ 0, 0 ≤ ρ ≤ 1 and every λ ∈ [0, ∞] they give the largest power of a feasible Gaussian test at each fixed τ ≥ 0. Lean proves the upper bound by the Neyman-Pearson lemma at the closest null drift, and a threshold test, or the constant test when the shift is zero, attains it. The transfer between overlapping records and Gaussian paths is a separate step.

## Build

```sh
lake exe cache get
lake build ConditionalDriftTestPower Solution
lake build ConditionalDriftTestPower.Verify
```

Companion result page: <https://mathdiscoveries.org/results/power-of-conditional-drift-tests>

License: Apache 2.0.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
