# Exact matching of three shuffled Gaussian lists

**Paired Monte Carlo study · 14 December 2026 · 36,000 paired trials**

**The ordinary linear program recovered more complete matchings in all 15 main settings.** In the nine settings inside the information interval of interest, the ordinary score achieved **93.36%** exact recovery. The transformed score achieved **86.55%**. The ordinary score led by **6.81 percentage points** with a paired 95% confidence interval of **6.39 to 7.23 points**.

This is a finite-sample comparison in a symmetric Gaussian model. The theorem for the transformed score guarantees high-probability recovery in a limit. It makes no prediction of superiority at finite sizes. This experiment leaves the ordinary LP's asymptotic recovery threshold open.

![Line charts of ordinary and transformed exact recovery, half-edge certificate pass rates and paired differences by cut information](summary/comparison.png)

## Primary comparison

Each list contains one row per object. All three lists are shuffled. A success requires every correspondence to be right and the LP optimum to be unique, including against fractional solutions. Both methods saw exactly the same observations. Each row below combines three equally weighted signal strengths with 2,000 paired trials each.

| Rows per list | Features | Ordinary correct | Transformed correct | Only ordinary | Only transformed | Ordinary lead in points |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 1,151 | 5,512 (91.87%) | 5,122 (85.37%) | 456 | 66 | 6.50 |
| 16 | 2,729 | 5,615 (93.58%) | 5,218 (86.97%) | 459 | 62 | 6.62 |
| 32 | 5,329 | 5,678 (94.63%) | 5,239 (87.32%) | 494 | 55 | 7.32 |
| **All** | | **16,805 (93.36%)** | **15,579 (86.55%)** | **1,409** | **183** | **6.81** |

Both methods succeeded 15,396 times. Neither recovered the unique true matching in 1,012 trials. A tie at the planted score counts as a failure. All nine target cells and both outside comparisons at each n favored the ordinary score. Across the 15 cells, the largest Holm-adjusted paired test p-value was 0.00146. The [full table](summary/by_cell.csv) gives effect estimates, uncertainty intervals, primary and auxiliary methods, diagnostics and runtime by cell. [Totals](summary/totals.json) are also available as JSON.

## What the certificate misses

[Wang and Hu's Proposition 22(b)](https://arxiv.org/pdf/2611.32892v1#page=20) concerns one way of proving LP optimality. After fitting the models, we used the true correspondence to test those particular half-edge prices. This check passed on 7,052 of 18,000 trials (39.18%). **Of 10,948 trials where it failed, the ordinary LP was still exactly right on 9,753 (89.08%).** In each of those cases separate dual prices proved the planted assignment uniquely optimal.

A particularly clear example is 32 rows at $b=2.2$. The information ratio $I_*/\log n$ was 2.123. The half-edge prices passed 199 times in 2,000 trials. The ordinary LP succeeded 1,769 times. The transformed LP succeeded 1,508 times.

## What causes the errors

The ordinary LP returned 1,185 uniquely optimal but incorrect integer assignments and 10 strictly optimal fractional plans in the primary grid. The transformed LP produced 2,412 incorrect integer optima, six fractional optima and three cases with equal alternatives. It recovered one of the ten ordinary fractional cases.

In this equal-correlation model, the best **integer** assignment under the ordinary score is exactly the maximum-likelihood estimate. With uniformly random orders, maximum likelihood also maximizes the probability of getting the entire assignment right. When the ordinary LP returns an integral optimum, it already solves that integer problem. Any average improvement available over it in this idealized model is bounded by how often the relaxation fails to give an integral answer. See the [derivation and additional test](DIAGNOSTIC.md).

The extra [integer optimization](summary/integer.csv) found that enforcing integrality recovered just **one additional true matching in 18,000 trials**. The exact integer score recovered 16,806. In the other nine fractional cases the best integer matching was also wrong. This diagnostic was added after early results and is separate from the fixed primary analysis.

### Three reproducible witnesses

The following cases were chosen after inspection. The [standalone verifier](verify_examples.py) checks them from [hexadecimal pair scores and witnesses](examples.json) with exact rational arithmetic, independently of the numerical optimizer.

| n | b | Replicate | Verified observation |
|---:|---:|---:|---|
| 8 | 2.5 | 39 | The ordinary LP uniquely recovers the truth despite negative half-edge slack. The transform uniquely picks a different assignment. |
| 8 | 2.5 | 336 | The transform recovers the truth. The ordinary LP uniquely picks a different assignment. |
| 16 | 2.2 | 1,000 | The truth is the unique best integer assignment under the ordinary score. A feasible fractional plan beats it by 0.614491 score units. The transform also misses the truth. |

## All 15 main settings

The signal parameter is $b=d\rho^2/\log n$. Each cell holds 2,000 independent paired trials. The principal analysis combines the rows at $b=2.2,2.5,2.8$. The information ratio uses the exact finite covariance formula.

| n | b | Information ratio | Ordinary | Transformed | Half-edge passes | Ordinary lead in points |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 1.6 | 1.523 | 60.45% | 48.00% | 11.95% | 12.45 |
| 8 | 2.2 | 2.077 | 86.35% | 77.35% | 34.70% | 9.00 |
| 8 | 2.5 | 2.353 | 93.10% | 86.05% | 48.25% | 7.05 |
| 8 | 2.8 | 2.627 | 96.15% | 92.70% | 59.70% | 3.45 |
| 8 | 3.4 | 3.171 | 98.90% | 97.15% | 80.10% | 1.75 |
| 16 | 1.6 | 1.540 | 49.40% | 32.20% | 1.50% | 17.20 |
| 16 | 2.2 | 2.105 | 88.55% | 76.90% | 21.05% | 11.65 |
| 16 | 2.5 | 2.386 | 94.50% | 89.05% | 38.45% | 5.45 |
| 16 | 2.8 | 2.665 | 97.70% | 94.95% | 58.30% | 2.75 |
| 16 | 3.4 | 3.222 | 99.60% | 98.85% | 83.15% | 0.75 |
| 32 | 1.6 | 1.552 | 33.80% | 16.05% | 0.00% | 17.75 |
| 32 | 2.2 | 2.123 | 88.45% | 75.40% | 9.95% | 13.05 |
| 32 | 2.5 | 2.407 | 96.80% | 90.25% | 29.30% | 6.55 |
| 32 | 2.8 | 2.690 | 98.65% | 96.30% | 52.90% | 2.35 |
| 32 | 3.4 | 3.254 | 99.95% | 99.40% | 85.00% | 0.55 |

## Controls and interpretation

On **3,000 independent-noise trials**, neither LP recovered the hidden correspondence. Even so, the ordinary LP produced 1,523 unique integer optima and the transformed LP produced 2,181. A solver can be certain which matching optimizes a score on noise. That certainty is different from evidence for a real correspondence.

Across the primary trials, two separate pairwise assignments recovered the whole answer in 33.98% of cases. The midpoint version of layered screening recovered every row in 14 of 18,000 cases. This screening method targets almost-exact recovery, so the mean fraction of correct complete triples is also useful. It was 30.40% for screening, 82.21% for pairwise assignments, 98.69% for the ordinary LP and 97.45% for the transformed LP. The LP figures are fractions of mass on true triples, allowing fractional outputs. These small sizes are far below those in the source paper's screening simulations.

The score itself explains most disagreements. In 1,403 of the 1,409 primary trials where only the ordinary method succeeded, the transformed objective had a **unique but wrong integral** optimum. In 182 of the 183 reverse cases the ordinary objective had a unique but wrong integral optimum. No change to numerical precision, tie breaking or rounding can reverse those certified winners for the supplied scores.

**The concrete next question** is whether the unmodified LP already achieves exact recovery for three weakly correlated Gaussian views with $I_*\ge (2+\varepsilon)\log n$. A proof would need better dual prices or a different argument controlling fractional competitors. A counterexample would need an asymptotic family proving that the relaxation fails with nonvanishing probability. Neither isolated fractional witnesses nor finite recovery rates settle that question.

## Separate check of the explicit example

For the example with $d=n$ and $b=2.5$ discussed in the Lean audit, the ordinary LP recovered 2,682 of 3,000 assignments (89.40%) and the transformed LP recovered 2,516 (83.87%). The per-coordinate correlations at these small n are large. This example is separate from the primary weak-correlation grid.

| n = d | Correlation | Information ratio | Ordinary | Transformed |
|---:|---:|---:|---:|---:|
| 8 | 0.806 | 2.446 | 93.1% | 89.1% |
| 16 | 0.658 | 2.133 | 89.8% | 84.3% |
| 32 | 0.520 | 2.033 | 85.3% | 78.2% |

## Computation and checks

The paired sweep took **10 minutes 43 seconds** on one low-priority CPU worker on an Apple M5. The system time utility reported 127.7 MiB maximum resident memory. No rented hardware was used. All 36,000 pairs were classified with zero solver errors, timeouts or unresolved outcomes. This count includes 30,000 main trials, 3,000 independent controls and 3,000 trials of the separate example.

The median per-trial solver times in the primary cells, including optimality checks, were 1.74, 2.53 and 5.61 ms for the ordinary LP at 8, 16 and 32 rows. The corresponding times for the transformed LP were 1.76, 2.91 and 9.57 ms. The two methods share the cost of generating data and computing pair scores. Timings are implementation-specific and can have a long upper tail.

The [full-matrix recheck](summary/validation.json) reconstructed the first and last trial from every cell and solved both LPs with an interior-point method. All 132 comparisons agreed within $4.55\times 10^{-13}$ on objective gain. For all 131 cases with strict certificates the mass on the planted triples agreed exactly. Both solvers use HiGHS. The separate [unit tests and rational witness checks](summary/checks.txt) also passed.

Across the full 30,000-trial main grid the ordinary LP returned a fractional optimum 238 times. The extra integer computation recovered 20 more true assignments, 19 of them at $b=1.6$, below the target interval. The separate example had one fractional result and enforcing integrality did not recover the truth there.

## Review and reproduction

- [Fixed design](PLAN.md) and [checksum](PLAN.sha256)
- [Model, algorithms, verification and limitations](METHODS.md)
- [Analysis outputs and raw data guide](DATA.md)
- [Run metadata](results/run.json) and [execution log](results/run.log)
- [Reproduction instructions](REPRODUCE.md) and [checksums](SHA256SUMS)

The archived records contain per-trial measurements and deterministic seed identifiers. The generator reproduces the observations on demand. No historical ciphertext or historical recovery key enters the benchmark.
