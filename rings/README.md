# Sparse random equations over finite abelian groups

Amund S. Erichsen · [amund.s.erichsen@proton.me](mailto:amund.s.erichsen@proton.me)

[Paper](rings.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25428080) · [BibTeX](citation.bib) · [LaTeX](tex/rings.tex) · [Proof index](lean/INDEX.tsv) · [Verification log](VERIFICATION.txt)

Each row of a sparse random system applies $k$ random homomorphisms between
finite abelian groups to $k$ distinct variables and asks for a random right
side. The paper classifies when such a system is solvable. If a finite tree
of rows is already inconsistent, solvability is lost at $m\asymp n^{1-1/\ell}$
rows, where $\ell$ is the size of the smallest such tree, and the limiting
probability in the window is $\exp(-\omega_\ell c^\ell/\ell!)$. Otherwise,
for $k\ge 3$ and no common constant solution, there is a sharp threshold at
a linear number of rows, given by a variational formula over subgroup laws.
For multiplication in a finite commutative ring with independent coefficients
this proves Conjecture 1.11 of Gao and Morrison (arXiv:2609.23282). The
threshold is at least that of binary XORSAT, with an exact test for equality
when the maps are onto, and equality whenever the supported coefficients
generate a principal ideal.

## Reading the paper

1. [Theorems 1 and 2 and Corollary 3](rings.pdf#page=2) state the three
   regimes, the comparison with binary XORSAT and the ring case.
2. [Propositions 8 and 9](rings.pdf#page=10) give the limit of the
   normalized logarithm of the kernel size as a maximum over fixed laws.
3. [Propositions 14 and 15](rings.pdf#page=16) turn a vanishing deficit
   into solvability below the threshold and prove failure above it.
4. [Proposition 18](rings.pdf#page=20) certifies threshold intervals, and
   [Proposition 19 and Theorem 20](rings.pdf#page=21) treat the smallest
   unsatisfiable tree and the sublinear window.
5. [Theorems 21 and 22](rings.pdf#page=26) compare with binary XORSAT.
   [Corollaries 24 and 25](rings.pdf#page=29) cover principal coefficient
   ideals and a two-form example on a nonprincipal ring.

## How to read the formal results

Start with the ring statement [`ModuleSAT.FiniteRing.sharp`](lean/ModuleSAT/RingStatement.lean#L71)
and the definitions it uses in [RingModel.lean](lean/ModuleSAT/RingModel.lean),
then the general statements [`ModuleSAT.Statement.sharp`](lean/ModuleSAT/Statement.lean#L56),
[`ModuleSAT.Statement.sublinear`](lean/ModuleSAT/TreeStatement.lean#L37) and
[`ModuleSAT.Statement.kernel_limit`](lean/ModuleSAT/KernelStatement.lean#L57).
A distribution is a nonnegative vector of total mass one on a finite type.
A sampled row pairs $k$ additive maps with a list of variable indices
conditioned to be distinct. The index $n$ counts $n+1$ variables.

The formal proofs use a fixed number of rows and finite differences.
Sections 3 to 7 of the paper use Poissonized systems for a shorter
derivation of the same conclusions, so several lemmas there are proved
only in the text. The table follows the numbering of the paper and says
for each result what Lean covers. Sorting the columns into the convention
of Gao and Morrison, the identification of iterated dual numbers with a
polynomial quotient, the running-time analysis, interval arithmetic and
simulations are written arguments or computational checks.

| Paper | Result | Lean declaration or scope |
| --- | --- | --- |
| [Theorem 1](rings.pdf#page=2) | Classification of the threshold regimes | [`ModuleSAT.Statement.constant_case`](lean/ModuleSAT/Statement.lean#L52), [`ModuleSAT.Statement.kernel_limit`](lean/ModuleSAT/KernelStatement.lean#L57), [`ModuleSAT.Statement.sharp`](lean/ModuleSAT/Statement.lean#L56), [`ModuleSAT.Statement.sublinear`](lean/ModuleSAT/TreeStatement.lean#L37). The deterministic-count probability and kernel limits, including the tree window, are formalized. The running time analysis and auxiliary Poisson proof are in the paper. |
| [Theorem 2](rings.pdf#page=2) | Comparison with binary XORSAT | The introductory comparison collects the lower bound and the onto-map and principal-ideal criteria. See Theorems 21 and 22 and Corollary 24 for the underlying statements. |
| [Corollary 3](rings.pdf#page=3) | Gao–Morrison’s conjecture for product coefficients | [`ModuleSAT.FiniteRing.obstruction_size`](lean/ModuleSAT/RingCorollaries.lean#L19), [`ModuleSAT.FiniteRing.sharp`](lean/ModuleSAT/RingStatement.lean#L71), [`ModuleSAT.FiniteRing.unblocked`](lean/ModuleSAT/RingCorollaries.lean#L27). Fixed margins for the product law are formalized. Sorting the columns and comparing the tree conventions are explained in the paper. |
| [Lemma 4](rings.pdf#page=5) | Projections after pinning | [`ModuleSAT.pin_budget`](lean/ModuleSAT/Pins.lean#L45), [`ModuleSAT.pin_gap`](lean/ModuleSAT/Pins.lean#L36). Poissonized intermediate proof. Related declarations prove finite-count results by a different route. |
| [Lemma 5](rings.pdf#page=5) | Fixedness of a subsequential limit | [`ModuleSAT.cavity_test`](lean/ModuleSAT/Cavity.lean#L55), [`ModuleSAT.residual_fixed`](lean/ModuleSAT/Consistency.lean#L84), [`ModuleSAT.residual_limit`](lean/ModuleSAT/Consistency.lean#L61). Poissonized intermediate proof. Related declarations prove finite-count results by a different route. |
| [Lemma 6](rings.pdf#page=7) | Concavity along ordered segments | [`ModuleSAT.gain_support`](lean/ModuleSAT/Ordered.lean#L66), [`ModuleSAT.ordered_step`](lean/ModuleSAT/Bethe.lean#L53). Poissonized intermediate proof. Related declarations prove finite-count results by a different route. |
| [Lemma 7](rings.pdf#page=9) | Averaged derivative bounds | Poisson differentiation and concentration of subgroup tests are proved in the paper. |
| [Proposition 8](rings.pdf#page=10) | Lower bound on log kernel size | [`ModuleSAT.rank_lower`](lean/ModuleSAT/Lower.lean#L76), [`ModuleSAT.rank_upper`](lean/ModuleSAT/Limit.lean#L60), [`ModuleSAT.Statement.fixed_iff`](lean/ModuleSAT/KernelStatement.lean#L45), [`ModuleSAT.Statement.J_eq`](lean/ModuleSAT/KernelStatement.lean#L54). The text compares Poisson derivatives. The linked formal proof uses finite differences. |
| [Proposition 9](rings.pdf#page=10) | Upper bound by insertion | [`ModuleSAT.rank_lower`](lean/ModuleSAT/Lower.lean#L76), [`ModuleSAT.rank_upper`](lean/ModuleSAT/Limit.lean#L60), [`ModuleSAT.Statement.fixed_iff`](lean/ModuleSAT/KernelStatement.lean#L45), [`ModuleSAT.Statement.J_eq`](lean/ModuleSAT/KernelStatement.lean#L54). Poisson insertion and the auxiliary pin interval are treated in the text. Lean proves the finite-count kernel bound. |
| [Lemma 10](rings.pdf#page=13) | Variables in the obstruction | [`ModuleSAT.bad_stop`](lean/ModuleSAT/Stops.lean#L29) |
| [Lemma 11](rings.pdf#page=13) | Size of a nonempty obstruction | The prefix estimate for both sampling conventions is proved by counting in the text. |
| [Lemma 12](rings.pdf#page=15) | Vanishing probabilities and subgroups | [`ModuleSAT.support_test`](lean/ModuleSAT/Support.lean#L79). Poissonized intermediate proof. Related declarations prove finite-count results by a different route. |
| [Lemma 13](rings.pdf#page=15) | Conditional weight at the limiting law | [`ModuleSAT.delete_test_mean`](lean/ModuleSAT/Delete.lean#L62), [`ModuleSAT.positive_test`](lean/ModuleSAT/DeleteTail.lean#L60). Poissonized intermediate proof. Related declarations prove finite-count results by a different route. |
| [Proposition 14](rings.pdf#page=16) | Exact coverage from a vanishing deficit | [`ModuleSAT.delayed_target`](lean/ModuleSAT/Nononto.lean#L29), [`ModuleSAT.distinct_coverage`](lean/ModuleSAT/Coverage.lean#L81), [`ModuleSAT.pressure_needs_common`](lean/ModuleSAT/LinearCase.lean#L51). The pinned Poisson minimum is proved in the paper. Lean proves deterministic-count coverage and the subgroup implications. |
| [Proposition 15](rings.pdf#page=16) | Failure above the linear threshold | [`ModuleSAT.Statement.sharp`](lean/ModuleSAT/Statement.lean#L56). The Poisson statement is proved in the paper. Lean proves the above-threshold result for deterministic counts. |
| [Lemma 16](rings.pdf#page=18) | A maximum over the simplex | [`ModuleSAT.Statement.simplex`](lean/ModuleSAT/Effective.lean#L13) |
| [Lemma 17](rings.pdf#page=20) | Growth after a positive deficit | Integration of the deficit in the Poisson model is proved in the text. |
| [Proposition 18](rings.pdf#page=20) | Certifying a threshold interval | [`ModuleSAT.penalty_close`](lean/ModuleSAT/Modulus.lean#L61), [`ModuleSAT.score_near`](lean/ModuleSAT/Modulus.lean#L42), [`ModuleSAT.Statement.arbitrary_precision`](lean/ModuleSAT/Effective.lean#L48), [`ModuleSAT.Statement.finite_grid`](lean/ModuleSAT/Effective.lean#L19) |
| [Proposition 19](rings.pdf#page=21) | Smallest unsatisfiable tree | [`ModuleSAT.First.optimum`](lean/ModuleSAT/Realize.lean#L92), [`ModuleSAT.Statement.finite_test`](lean/ModuleSAT/TreeStatement.lean#L30). Minimum obstruction and finite stopping rule. Running time is a written analysis. |
| [Theorem 20](rings.pdf#page=22) | The sublinear transition | [`ModuleSAT.Statement.sublinear`](lean/ModuleSAT/TreeStatement.lean#L37). The exact window limit, including the weight in equation (45), is in ModuleSAT.Statement.sublinear. The weight is defined in TreeStatement.lean. |
| [Theorem 21](rings.pdf#page=26) | Surjective maps and the binary bound | [`ModuleSAT.Statement.exact_test`](lean/ModuleSAT/ExtremalStatement.lean#L62), [`ModuleSAT.Statement.extremal`](lean/ModuleSAT/ExtremalStatement.lean#L26), [`ModuleSAT.Statement.worst`](lean/ModuleSAT/ExtremalStatement.lean#L55). Full-image comparison under the hypotheses of the statement. |
| [Theorem 22](rings.pdf#page=27) | The subgroup test near the binary threshold | [`ModuleSAT.Statement.exact_test`](lean/ModuleSAT/ExtremalStatement.lean#L62), [`ModuleSAT.Statement.extremal`](lean/ModuleSAT/ExtremalStatement.lean#L26), [`ModuleSAT.Statement.worst`](lean/ModuleSAT/ExtremalStatement.lean#L55) |
| [Proposition 23](rings.pdf#page=28) | Comparison by an automorphism | [`ModuleSAT.disjoint_loss`](lean/ModuleSAT/Nononto.lean#L22), [`ModuleSAT.disjoint_test`](lean/ModuleSAT/Nononto.lean#L41), [`ModuleSAT.nononto_bound`](lean/ModuleSAT/Nononto.lean#L14), [`ModuleSAT.stabilized`](lean/ModuleSAT/Shear.lean#L55) |
| [Corollary 24](rings.pdf#page=29) | Principal coefficient ideal | [`ModuleSAT.FiniteRing.principal_dk`](lean/ModuleSAT/RingCorollaries.lean#L43), [`ModuleSAT.FiniteRing.principal_threshold`](lean/ModuleSAT/Principal.lean#L34), [`ModuleSAT.LargestRoot.identity`](lean/ModuleSAT/FieldFormula.lean#L101) |
| [Corollary 25](rings.pdf#page=30) | Two forms on a nonprincipal ring | [`ModuleSAT.TwoForm.probability_reduction`](lean/ModuleSAT/TwoReduction.lean#L58), [`ModuleSAT.TwoForm.scalar.formula`](lean/ModuleSAT/TwoPotential.lean#L66), [`ModuleSAT.TwoForm.scalar.trial`](lean/ModuleSAT/TwoTrial.lean#L75), [`ModuleSAT.TwoForm.sharp`](lean/ModuleSAT/TwoStatement.lean#L27). The formal model uses iterated dual numbers. The quotient-ring identification is in the text. |

Cited in the paper outside the numbered statements: [`ModuleSAT.FiniteRing.mod_four`](lean/ModuleSAT/RingExamples.lean#L49), [`ModuleSAT.FiniteRing.mod_nine`](lean/ModuleSAT/RingExamples.lean#L58).

## Verification

[Audit.lean](lean/Audit.lean) lists 1,271 theorem names in 186 modules.
The [verification log](VERIFICATION.txt) records the build and the replay
of their export by Lean, Lean4Lean and Nanoda. The only axioms are
propositional extensionality, classical choice and quotient soundness.

To rebuild, install Lean 4.36.0 through elan and run `./verify.sh --cache`
in [lean](lean). Mathlib is pinned to revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in the manifest. With
`leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin` in the toolchain
bin directory, `./verify.sh --cache --replay` repeats the three kernel checks.

The numerical checks use the Python standard library (3.11 or later):

```sh
cd checks
python3 -B forms.py    # exact rational brackets for the thresholds in Section 11
python3 -B trees.py    # tree-size exponent by two independent computations
python3 -B survey.py   # exact GF(2) feasibility of sampled systems
```

The saved outputs are [forms.txt](checks/forms.txt), [trees.txt](checks/trees.txt)
and [survey.txt](checks/survey.txt).

## AI use

OpenAI Codex (GPT-6.3 Astra) was the primary tool for proof development,
Lean formalization, computational checks and drafting. Google Gemini
(Gemini 4 Neon) and Anthropic Claude (Claude Fable 5.2) assisted with
review and revision. The author takes full responsibility for the content.

## Citation and rights

Amund S. Erichsen, *Sparse random equations over finite abelian groups*, preprint, version 1.0.0, December 2026.
[doi:10.5281/zenodo.25428080](https://doi.org/10.5281/zenodo.25428080) · [GitHub release](https://github.com/aserich/math/releases/tag/rings-v1.0.0)

Copyright © 2026 Amund S. Erichsen. All rights reserved in the manuscript and LaTeX sources.
The [MIT license](LICENSE-MIT.txt) applies only to the author's Lean source files,
Python scripts and shell scripts. Third-party dependencies retain their own licenses.
