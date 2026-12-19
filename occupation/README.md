# The satisfiability threshold for regular r-in-k occupation

Amund S. Erichsen · [amund.s.erichsen@proton.me](mailto:amund.s.erichsen@proton.me)

[Paper](occupation.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25428878) · [BibTeX](citation.bib) · [LaTeX](tex/occupation.tex) · [Proof index](lean/INDEX.tsv) · [Verification log](VERIFICATION.txt)

Mark some of $n$ variables so that every constraint sees exactly $r$ marked
variables among its $k$ neighbours, where each variable lies in $d$
constraints. On uniform simple $(d,k)$-biregular bipartite graphs and in the
configuration model, the paper proves the threshold predicted by Zdeborová
and Krzakala for every $1\le r<k$,
$$d_*=\frac{kh(r/k)}{kh(r/k)-\log\binom{k}{r}}.$$
Solutions exist with high probability for $d<d_*$ and do not for $d>d_*$.
The cases $r=1$ (Cooper, Frieze, Molloy and Reed; Moore) and $r=2$
(Panagiotou and Pasch) were known. Every solution marks the same number of
variables, which makes the sum of centered overlaps over all pairs of
solutions nonnegative, so an entropy bound is needed on one side of the
overlap only. Below the threshold the paper also gives the limit law of
the normalized number of solutions, contiguity of the uniform and planted
laws, and the same statements for $r$-factors of random regular uniform
hypergraphs.

## Reading the paper

1. [Theorem 1](occupation.pdf#page=2) states the threshold and the
   logarithm of the number of solutions. The introduction explains why one
   side of the overlap suffices.
2. [Lemma 2](occupation.pdf#page=5) is the one-sided entropy
   inequality. [Lemma 4](occupation.pdf#page=8) is the sum of
   squares that holds on every instance.
3. [Section 5](occupation.pdf#page=9) proves the sharp upper bound
   on the second moment and [Proposition 7](occupation.pdf#page=14)
   the matching lower bound from short cycles.
4. [Theorem 8](occupation.pdf#page=15) gives
   the fluctuations. Corollaries [9](occupation.pdf#page=16),
   [10](occupation.pdf#page=17) and
   [11](occupation.pdf#page=18) treat dual factors,
   planting and typical pairs of solutions.
5. [Section 7](occupation.pdf#page=19) compares with
   earlier results, including Adler and Haber for $d=2$ and Frieze and
   Pérez-Giménez for unions of perfect matchings.

## How to read the formal results

Start with [`Occupy.Statement.occupation`](lean/occupation/lean/Occupy/Statement.lean#L38)
and the definitions above it in the same file. The sample space is all
$n\times(dn/k)$ Boolean matrices with every row sum $d$ and every column
sum $k$. The count runs over all Boolean vectors on the rows with exactly
$r$ selected rows in each column. Below the threshold the event requires
a positive count and the stated accuracy of $(\log Z)/n$, so a graph
without solutions counts as a failure. The limits run over all sizes with
$k\mid dn$ and $k\mid rn$.
[`Occupy.Statement.configuration`](lean/occupation/lean/Occupy/Configuration.lean#L38)
is the same statement for uniform bijections of sockets, and
[`Occupy.Statement.fluctuations`](lean/occupation/lean/Occupy/LawStatement.lean#L41)
the limit law on simple incidence graphs.

There are three Lean projects. [lean/occupation/lean](lean/occupation/lean)
is standalone and proves the threshold and finite-product limits.
[lean/planting](lean/planting) adds the dual hypergraph model, planting
and typical pairs, and [lean/fluctuations](lean/fluctuations) the infinite
product. The last two import the first by relative path, so keep the
directory layout. The table follows the traceability table of the paper.

| Paper | Lean declaration or scope |
| --- | --- |
| [Theorem 1](occupation.pdf#page=2) | [`Occupy.Statement.occupation`](lean/occupation/lean/Occupy/Statement.lean#L38), [`Occupy.Statement.configuration`](lean/occupation/lean/Occupy/Configuration.lean#L38) |
| Exact cover and 3-in-6 | [`Occupy.Statement.exact_cover`](lean/occupation/lean/Occupy/Checks.lean#L12), [`Occupy.Statement.three_in_six`](lean/occupation/lean/Occupy/Checks.lean#L34) |
| [Lemma 2, (4) for $x>0$ and all of (5)](occupation.pdf#page=5) | [`Occupy.factor_dec`](lean/occupation/lean/Occupy/Ratio.lean#L81), [`Occupy.tilt`](lean/occupation/lean/Occupy/Dual.lean#L51), [`Occupy.coefficient_bound`](lean/occupation/lean/Occupy/CoefficientBound.lean#L61) |
| Endpoint and entropy remarks | In the text only. Infimum at $x=0$, curvature at $u=0$ and discussion of (4). |
| [Lemma 3](occupation.pdf#page=7) | [`Occupy.pairN_div`](lean/occupation/lean/Occupy/PairLaw.lean#L13), [`Occupy.pair_average`](lean/occupation/lean/Occupy/PairLaw.lean#L32), [`Occupy.E_Y_sq`](lean/occupation/lean/Occupy/PairLaw.lean#L41) |
| [Lemma 4](occupation.pdf#page=8) | [`Occupy.overlap`](lean/occupation/lean/Occupy/Overlap.lean#L27), [`Occupy.diff_sign`](lean/occupation/lean/Occupy/WiringMoment.lean#L40), [`Occupy.weighted_sign`](lean/occupation/lean/Occupy/WiringMoment.lean#L57) |
| Tail estimates (16), (19) | [`Occupy.left_exp`](lean/occupation/lean/Occupy/Localization.lean#L57), [`Occupy.collar_bound`](lean/occupation/lean/Occupy/Collar.lean#L37) |
| [Lemma 5](occupation.pdf#page=10) | [`Occupy.res_uniform`](lean/occupation/lean/Occupy/Mix.lean#L67) |
| Upper bound (21) | [`Occupy.center_bound`](lean/occupation/lean/Occupy/Center.lean#L30), [`Occupy.sum_W_bound`](lean/occupation/lean/Occupy/SecondBound.lean#L69), [`Occupy.wiring_second_upper`](lean/occupation/lean/Occupy/WiringMoment.lean#L66) |
| [Lemma 6, two laws](occupation.pdf#page=11) | [`Occupy.bias`](lean/occupation/lean/Occupy/Bias.lean#L73), [`Occupy.ordinary_generating`](lean/occupation/lean/Occupy/TwoLaws.lean#L46), [`Occupy.planted_generating`](lean/occupation/lean/Occupy/TwoLaws.lean#L57) |
| [Lemma 6, cycle counts](occupation.pdf#page=11) | [`Occupy.spacing_limit`](lean/occupation/lean/Occupy/Girth.lean#L35), [`Occupy.planted_spacing`](lean/occupation/lean/Occupy/ConditionalMean.lean#L24), [`Occupy.poisson_from_pgf`](lean/occupation/lean/Occupy/DiscreteLimit.lean#L61) |
| Isolation estimate | [`Occupy.dirty_count`](lean/occupation/lean/Occupy/Clean.lean#L65) (missing edge). The text gives a different proof using forests. |
| [Proposition 7](occupation.pdf#page=14) | [`Occupy.wiring_second`](lean/occupation/lean/Occupy/MomentLimit.lean#L35), [`Occupy.gapSq_limit`](lean/occupation/lean/Occupy/MomentLimit.lean#L44) |
| Positivity and log count | [`Occupy.predictor_inv_limit`](lean/occupation/lean/Occupy/Predictor.lean#L86), [`Occupy.wiring_below`](lean/occupation/lean/Occupy/WiringLimit.lean#L53) |
| Simple incidence mean | [`Occupy.Statement.expected_solutions`](lean/occupation/lean/Occupy/LawStatement.lean#L33) |
| Finite products | [`Occupy.joint_limit`](lean/occupation/lean/Occupy/Joint.lean#L73), [`Occupy.Statement.fluctuations`](lean/occupation/lean/Occupy/LawStatement.lean#L41) |
| [Theorem 8, joint limit](occupation.pdf#page=15) | [`Occupy.Statement.infinite_product`](lean/fluctuations/Fluctuations/Statement.lean#L14), [`Occupy.Statement.incidence_product`](lean/fluctuations/Fluctuations/Models.lean#L11) |
| Degree two, $H=2$ | [`Occupy.Statement.degree_two_conditioned`](lean/occupation/lean/Occupy/Checks.lean#L51) |
| [Corollary 9, dual $r$-factors](occupation.pdf#page=16) | [`Occupy.Statement.dual_factors`](lean/planting/Planting/DualStatement.lean#L16), [`Occupy.Statement.dual_product`](lean/fluctuations/Fluctuations/Models.lean#L30), [`Occupy.Dual.wire_sum`](lean/planting/Planting/Forget.lean#L20), [`Occupy.Dual.factors_eq`](lean/planting/Planting/Forget.lean#L40) |
| Repeated edges | [`Occupy.Dual.no_duplicates`](lean/planting/Planting/Spacing.lean#L34), [`Occupy.Dual.twins_iff`](lean/planting/Planting/Twin.lean#L38). The explicit rate is proved only in the text. |
| [Corollary 10, conditioned matchings](occupation.pdf#page=17) | [`Occupy.Statement.planting`](lean/planting/Planting/Statement.lean#L12), [`Occupy.Statement.same_instance`](lean/planting/Planting/Statement.lean#L32), [`Occupy.Planting.close_scaled`](lean/planting/Planting/Energy.lean#L69) |
| [Corollary 10, simple hypergraphs](occupation.pdf#page=17) | [`Occupy.Statement.dual_planting`](lean/planting/Planting/FactorStatement.lean#L14), [`Occupy.Statement.dual_same_instance`](lean/planting/Planting/FactorStatement.lean#L47) |
| [Corollary 11](occupation.pdf#page=18) | [`Occupy.Statement.typical`](lean/planting/Planting/Statement.lean#L56), [`Occupy.Statement.dual_planting`](lean/planting/Planting/FactorStatement.lean#L14), [`Occupy.Planting.offset_limit`](lean/planting/Planting/AverageOffset.lean#L44) |
| Limits of contiguity | Comparison in the text and parity example. |

## Verification

The three projects list 609, 141 and 40 theorem names in their `Audit.lean`
files. The [verification log](VERIFICATION.txt) records each build and the
replay of each export by Lean, Lean4Lean and Nanoda. The only axioms are
propositional extensionality, classical choice and quotient soundness.

To rebuild, install Lean 4.36.0 through elan and run `./verify.sh --cache`
in `lean/occupation/lean`, then in `lean/planting` and `lean/fluctuations`. Mathlib is pinned to revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in the manifests. With
`leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin` in the toolchain
bin directory, add `--replay` to repeat the three kernel checks.

The exact enumeration and the finite-size table of Appendix A use the
Python standard library (3.12, about a minute):

```sh
cd checks
python3 -B counts.py | diff - counts.txt
```

## AI use

OpenAI Codex (GPT-6.3 Astra) was the primary tool for proof development,
Lean formalization, computational checks and drafting. Google Gemini
(Gemini 4 Neon) and Anthropic Claude (Claude Fable 5.2) assisted with
review and revision. The author takes full responsibility for the content.

## Citation and rights

Amund S. Erichsen, *The satisfiability threshold for regular r-in-k occupation*, preprint, version 1.0.0, December 2026.
[doi:10.5281/zenodo.25428878](https://doi.org/10.5281/zenodo.25428878) · [GitHub release](https://github.com/aserich/math/releases/tag/occupation-v1.0.0)

Copyright © 2026 Amund S. Erichsen. All rights reserved in the manuscript and LaTeX sources.
The [MIT license](LICENSE-MIT.txt) applies only to the author's Lean source files,
Python scripts and shell scripts. Third-party dependencies retain their own licenses.
