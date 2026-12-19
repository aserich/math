# Paired Gaussian matching study

**Fixed design, 14 December 2026 UTC.** Written before any study or negative-control samples were drawn. The initial engineering check used constructed score tables with a large diagonal. Tests and engineering trials use separate seeds. This is a local protocol with a checksum, without third-party preregistration.

## Question and primary endpoint

Does replacing the ordinary sum of pair scores by the piecewise linear transform improve the probability of recovering **every** row in all three lists? Compare the two LPs on identical data. A success requires a unique integral optimum and the exact two planted relative permutations. Count fractional solutions, ties, unsolved or uncertified cases as failures, show them separately and bound any possible effect of unresolved cases. No rounding to turn a fractional solution into a match. Preserve every trial. No parameter tuning or data-dependent stopping.

The primary contrast is transformed minus linear success rate, equally weighted across the nine main grid cells with b = 2.2, 2.5, 2.8. All nine have exact cut-information ratios strictly between 2 and 3. Report a 95% interval using the independent strata and sample variances of the within-trial differences. Report the full grid, Wilson marginal intervals and both discordance counts. Per cell use exact conditional two-sided McNemar tests with Holm correction over 15 cells. Show conservative pointwise paired 95% intervals by subtracting endpoints of two 97.5% Clopper–Pearson intervals for the two discordance probabilities. The extra comparisons and timing summaries are descriptive.

## Inputs

- Three lists, independent standard normal source Z and noises E_a, each n by d. A row in view a is sqrt(rho) Z + sqrt(1-rho) E_a. All three lists receive fresh independent uniform row permutations. The covariance of each view is identity. Use the known cross-block rho I. All logarithms are natural.
- Main grid with n in {8, 16, 32}, d = ceil(128 (log n)^3), b in {1.6, 2.2, 2.5, 2.8, 3.4}, rho = sqrt(b log(n) / d). **2,000 independent samples per cell**, 30,000 paired trials. The d multiplier keeps rho below 0.08 and the intermediate cells inside the intended interval. Also report I*/log n using I* = -(d/2) log(1 - 2 rho^2/(1+rho)).
- Independent nulls, 200 per cell. Replace all three lists with independent Gaussian observations. Keep the same nominal parameters for the unaware decoder. Permuting a correlated list alone would preserve the alignment problem.
- Secondary check using the explicit example from the Lean work, d = n and b = 2.5, 1,000 samples for each n. These small n examples have much stronger per-coordinate correlation. Keep them separate from the main evidence. Total including controls and secondary runs is 36,000 paired trials.
- NumPy PCG64 with a separate SeedSequence for each (study key 202612140508, design 1 main / 2 null / 3 d=n, n, integer 10b, replicate 0-based). Distinct cells use independent streams. Keep hidden labels outside all solvers, recover displayed indices relative to the first list, score afterwards. Alternate LP evaluation order by replicate. Record seeds, software, timing and peak process RSS. Run one low-priority CPU worker with single-threaded BLAS and HiGHS. No GPU.

## Computation

Use a common set of pair scores s = rho times the row inner product, with A = d rho^2. The ordinary weights sum the three s values. The transformed weights sum F_A(s) = max(0, s/2 - A/8, 2s/3 - 2A/9). Both maximize over nonnegative triple masses with exactly one unit at each displayed row. Use the full n^3 LP or a restricted solve with complete pricing over all n^3 columns. Validate optimality and strictness separately, including comparison to the original dense enumeration on small inputs. Report numerical issues. Compare optimal anchor-to-view pair assignments and a three-view version of the paper's layered screening with midpoint thresholds, deterministic completion and no tuning.

As a post-hoc diagnostic, evaluate Wang and Hu's half-edge dual prices at the planted matching. Record whether they are feasible, and how often the ordinary LP succeeds when they fail. Distinguish failure of these prices from failure of the LP. Report the fraction of correct whole triples via mass on planted triples, including fractional outcomes. Report rates of true and false positive results on independent nulls. No inference about the asymptotic threshold from a small finite grid.

References are [Wang and Hu, original LP](https://arxiv.org/pdf/2611.32892v1#page=128), [Proposition 22(b)](https://arxiv.org/pdf/2611.32892v1#page=20), [Theorem 17](https://arxiv.org/pdf/2611.32892v1#page=17), and the local pre-existing three-view Python implementation (SHA-256 260cb327096677cd5101b96a60d04d4385e86ec3cff79883bc7e904c1ee104b3).
