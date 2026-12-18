# A Bethe formula for random clusters on locally tree-like graphs

Amund S. Erichsen · December 2026 · [amund.s.erichsen@proton.me](mailto:amund.s.erichsen@proton.me)

[Paper](bethe.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25382786) · [BibTeX](citation.bib) · [LaTeX](tex/bethe.tex) · [Formal verification](bethe.pdf#page=30) · [Theorem index](lean/INDEX.tsv) · [Full log](VERIFICATION.txt) · [Finite checkpoint](VERIFICATION-FINITE.txt)

The paper gives a binary Bethe formula for every real $q>1$ and bounded
nonnegative bond weights and fields. Each vertex marginal is constrained
to $[1/q,1]$. Equation (1.2) subtracts the bond normalization. Theorem 9
adds it back for the configuration model. Both the paper and the Lean
project are independent of the companion manuscript on locality.
[Proposition 15](bethe.pdf#page=28) identifies the maximum with the full
integer-color Potts Bethe functional, allowing asymmetric beliefs.
[Proposition 14](bethe.pdf#page=25) gives girth errors of order
$g^{-1/4}$ at bounded degree for all $q>1$ and degree-independent
errors of order $g^{-2}$ for $1<q<2$ and $g^{-3/2}$ for $q=2$.

## Reading the formal results

The [36-page paper](bethe.pdf) contains complete written proofs.
[Appendix B](bethe.pdf#page=30) prints 26 declaration headers.
Names below are relative to `Bethe`. The current numbering is in this table.
Older Lean comments use the original numbering. The four new entry points use the current numbering.
[The index](lean/INDEX.tsv) covers 4,064 theorems and lemmas in 561 modules.
[Audit.lean](lean/Audit.lean) checks every one.

| Paper | Lean entry points | Status |
| --- | --- | --- |
| [Theorem 1, finite graphs and tree limits](bethe.pdf#page=2) | [Paper.finite_graph](lean/Bethe/PaperFinite.lean#L26), [Paper.limits](lean/Bethe/PaperTree.lean#L57), [Paper.maximizer](lean/Bethe/PaperTree.lean#L44), [Paper.uniqueness](lean/Bethe/PaperTree.lean#L81) | Verified |
| [Corollary 2, finite covers](bethe.pdf#page=3) | [Paper.finite_graph](lean/Bethe/PaperFinite.lean#L26), [Graph.cover_upper](lean/Bethe/LiftPressure.lean#L31) | Verified |
| [Theorem 3, order rules](bethe.pdf#page=3) | [Paper.order_identity](lean/Bethe/PaperTree.lean#L97), [Net.Bond.Direct.finite_order](lean/Bethe/OrderOriginal.lean#L75) | Verified by a different route |
| [Lemma 4, seed entropy](bethe.pdf#page=4) | [Tree.SeedSystem.seed_lemma](lean/Bethe/SeedLemma.lean#L35) | Verified |
| [Lemma 5, directed fields](bethe.pdf#page=6) | [Tree.Solves.nonnegative](lean/Bethe/Flow.lean#L99), [Tree.Solves.ordered](lean/Bethe/Flow.lean#L73) | Verified |
| [Lemma 6, susceptibility](bethe.pdf#page=7) | [Tree.Markov.optimizing_chain](lean/Bethe/OptimalChain.lean#L64) | Verified |
| [Proposition 7, finite upper bound](bethe.pdf#page=11) | [Paper.finite_upper](lean/Bethe/PaperFinite.lean#L46) | Verified |
| [Lemma 8, separator](bethe.pdf#page=12) | [Paper.separator](lean/Bethe/PaperFinite.lean#L63) | Verified |
| [Theorem 9, prescribed degrees](bethe.pdf#page=16) | [Paper.prescribed](lean/Bethe/PaperConfiguration.lean#L23), [Paper.isolated](lean/Bethe/PaperConfiguration.lean#L46) | Verified by a different route |
| [Corollary 10, zero-field test](bethe.pdf#page=20) | [Paper.percolation](lean/Bethe/PaperPercolation.lean#L22) | Verified |
| [Corollary 11, degree-law threshold](bethe.pdf#page=20) | [Paper.threshold](lean/Bethe/PaperPercolation.lean#L42) | Verified |
| [Proposition 12, degree-free bounds](bethe.pdf#page=22) | [Paper.free_wired](lean/Bethe/PaperFinite.lean#L78) | Verified by a different route |
| [Corollary 13, forests and girth](bethe.pdf#page=24) | [Paper.forest](lean/Bethe/PaperFinite.lean#L84), [Paper.girth](lean/Bethe/PaperFinite.lean#L98) | Verified |
| [Proposition 14, sharper rates](bethe.pdf#page=25) | [Paper.rates](lean/Bethe/PaperRates.lean#L14), [Paper.rates_girth](lean/Bethe/PaperRates.lean#L24) | Verified with a different integration argument |
| [Appendix A.1–A.2, Boolean inequalities](bethe.pdf#page=27) | [Cube.association](lean/Bethe/CubeFacts.lean#L12), [Cube.ruozzi](lean/Bethe/Ruozzi.lean#L80) | Verified |
| [Proposition 15, full Potts comparison](bethe.pdf#page=28) | [Paper.potts_finite](lean/Bethe/PaperPotts.lean#L23), [Paper.potts_tree](lean/Bethe/PaperPotts.lean#L29) | Verified in the port representation |

### Definitions and proof route

**Finite graphs.** [Graph](lean/Bethe/Graph.lean) has an explicit finite
edge set and two endpoints for each edge. Loops and parallel edges are
allowed. [Clusters](lean/Bethe/Clusters.lean) defines the sum over edge
subsets and the component factors. [Binary](lean/Bethe/Binary.lean)
and [Lower](lean/Bethe/Lower.lean) define the two-spin optimization
and the constrained maximum. [AllCovers](lean/Bethe/AllCovers.lean)
allows any positive sheet number. [SheetLaw](lean/Bethe/SheetLaw.lean)
uses independent uniform permutations. [CycleWalk](lean/Bethe/CycleWalk.lean)
and [CycleCriterion](lean/Bethe/CycleCriterion.lean) connect the girth
test to closed paths, including cycles of lengths one and two.

**Trees.** [Network](lean/Bethe/Network.lean) uses countable vertex
numbers to present a locally finite rooted component. Transports are
invariant under isomorphism. [SameUnderlying](lean/Bethe/RawEquivalent.lean)
requires agreement on every invariant Borel event after forgetting the
auxiliary marks. [WeakBalls](lean/Bethe/RawLocalLimit.lean) uses continuous
tests on induced marked balls. The limit theorem derives unimodularity.
[PaperTree](lean/Bethe/PaperTree.lean) defines the supremum in the extended
reals so that a divergent edge loss has value $-\infty$. It also proves
that the optimum is finite and attained using measurable functions of
the underlying tree.

**Order rules.** [OrderBall](lean/Bethe/OrderBall.lean) allows either
orientation of the central edge. [OrderOriginal](lean/Bethe/OrderOriginal.lean)
passes to finite observations with the current and later tosses hidden.
The open component is taken on the original tree. The independent rule
at zero field is identified by [Net.Bond.Direct.independent_open](lean/Bethe/PairTheta.lean#L35).

**Prescribed degrees.** [Palm](lean/Bethe/Palm.lean) records the joint law of
degree and field and assumes only a finite first moment of the degree.
[Distributional](lean/Bethe/Distributional.lean) gives the message update
and value as integrals over independent inputs. The optimizing law also
satisfies the [edge independence statement](lean/Bethe/WordPalm.lean).
[CM.Config.Wire.uniform_matching](lean/Bethe/UniformPairs.lean#L72) proves uniformity on perfect matchings
of the half-edges. [MatchLimits](lean/Bethe/MatchLimits.lean) uses the
actual probabilities and mean absolute errors for this sampler. The
threshold in Corollary 11 includes infinite second moment and zero activity.

[GW.Data.update_law](lean/Bethe/Expectations.lean#L27) checks that the
recursion sends every message law to a probability law on nonnegative
messages. [GW.Data.normalizers](lean/Bethe/Expectations.lean#L37)
proves integrability of both terms of $J$ and the bond correction
without any message moment assumption. [CM.matching_iff](lean/Bethe/Expectations.lean#L74)
expresses the matching limit as convergence in $L^1$ and in probability,
including integrability at each finite size.

**Concrete applications.** [DegreeExamples.realized](lean/Bethe/DegreeExamples.lean#L69) applies Theorem 9
to graphs with $30(n+1)$ vertices of degree four and $2(n+1)$ of degree
five at $q=3$, $w=43/30$. It proves a gap greater than $661/100000$
between the limit and the zero-message value. [DegreeExamples.degenerate](lean/Bethe/DegreeExamples.lean#L124)
recovers $\log 3$ on edgeless graphs. [HeavyTail.strict](lean/Bethe/HeavyTail.lean#L77) applies
Corollary 11 to a law with mass $(3/4)4^{-n}$ at $2^n$ for $n\ge0$.
Its mean is $3/2$, and the second moment diverges.

**Proofs and examples.** [Section 5.1](bethe.pdf#page=10) follows
[Graph.lower_partial](lean/Bethe/Lower.lean#L44) and
[Graph.insertion](lean/Bethe/Insertion.lean#L62), including loops
and zero edge weights. [Section 5.3](bethe.pdf#page=13) separates
the cover comparison from the identification of the infimum and
the random-lift limit. The constant in Proposition 7 is independent
of the weight bound. Lemma 8 uses distance from a single endpoint.

For Theorem 3 the formal proof constructs finite approximations to
bounded-degree marked trees ([Tree.sofic](lean/Bethe/Sofic.lean#L74)), projects conditional
probabilities onto local observations and removes the cutoffs. The
direct entropy calculation and sampler coupling in
[Section 4](bethe.pdf#page=8) are written proofs. The three lemmas
on seeds, fields and the optimizing chain are verified separately.

[Section 6.4](bethe.pdf#page=18) uses three completions of four exposed
ports. The formal proof uses [GW.Branch.one_side](lean/Bethe/GWDecouple.lean#L73)
to obtain one-sided message dependence via a limiting coupling.
For Proposition 12, the paper gives both the free and wired bounds.
The verified estimate uses the one-sided [Model.mean_bracket](lean/Bethe/Bracket.lean#L64)
and [Model.integrated](lean/Bethe/FieldIntegral.lean#L78).
Proposition 14 uses [a squared-ratio comparison](lean/Bethe/SharpBracket.lean#L67)
at positive field. The certificate integrates a rational upper envelope.
The paper integrates the exponential estimate by substitution.

Proposition 15 allows arbitrary compatible color beliefs. The [finite score](lean/Bethe/PaletteUpper.lean#L15)
uses every edge once, including loops. The [tree score](lean/Bethe/PaletteLaw.lean#L51)
uses an extended nonnegative edge loss. The [tree bound](lean/Bethe/PaletteLimit.lean#L50)
uses finite bipartite approximations, [table repair](lean/Bethe/PalettePatch.lean#L14)
and continuity on the unfolded trees. The paper passes through finite lifts.
Appendix B explains the representation of unlabelled trees by balanced
ports and the ratio calculation behind [the scalar Potts BP witness](lean/Bethe/PaletteBP.lean#L60).
These identifications are given in prose. Verification applies to the statements
as printed, with the alternative proof routes indicated above.


Selected further results include [Net.Law.wired_value](lean/Bethe/WiredSelection.lean#L95),
[Regular.constraint](lean/Bethe/ConstraintExample.lean#L50), [Five.degree_law_example](lean/Bethe/FiveDegreeLaw.lean#L77), [Regular.regular_formula](lean/Bethe/RegularFormula.lean#L67),
[Regular.transition](lean/Bethe/RegularPhases.lean#L24), [Regular.pressure_jump](lean/Bethe/RegularPhases.lean#L45), [Regular.ising_threshold](lean/Bethe/IsingThreshold.lean#L69)
and [Bimodal.transition_interval](lean/Bethe/BimodalPhase.lean#L33).

## Reproduction

Run from the archive root. The manifest covers every supplied file except itself.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B lean/check_index.py
python3 -B checks/run.py
./build.sh --check
```

[The index check](lean/check_index.py) pairs each theorem and lemma in the
source files with a unique row of `INDEX.tsv` and a name in `Audit.lean`.
The Lean audit independently checks the recorded line ranges against
the compiler's declaration metadata.

The reference build uses A4, TeX Live 2026, pdfTeX 1.40.29, LaTeX
2026-11-01, amsart 2.20.6, Latin Modern, mathtools, microtype, xcolor,
geometry, fancyvrb and hyperref. [The reference check](checks/references.py)
checks labels, equation numbers and bibliography entries.
The script runs three passes in a fresh temporary directory and checks the
final log and PDF. Omit `--check` to build the PDF in place. Byte identity
depends on the TeX distribution and fonts. The bibliography is part of the source.

## Lean build and replay

The formalization uses Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). See the
[toolchain](lean/lean-toolchain) and [dependency manifest](lean/lake-manifest.json).
The build requires Elan, Git and Python 3.8 or later. Run the following
command to fetch the pinned packages, obtain the Mathlib cache, compile
the project and audit the axioms.

```sh
./lean/verify.sh --cache
```

For export and kernel replay, install compatible builds of
`leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin` in the pinned
Lean toolchain's `bin` directory. These tools must support Lean export
format 3.1.0. The local package cache and tool binaries are excluded from
the archive. With a populated cache, run

```sh
./lean/verify.sh --replay
```

A fresh checkout can use `./lean/verify.sh --cache --replay`. The script
checks the dependencies of each root, verifies that every named theorem
has a proof term in the export, checks its axiom inventory and passes the
same file to all three checkers. It removes the temporary export on exit.
The digest in [VERIFICATION.txt](VERIFICATION.txt) identifies the actual
export used for the recorded run. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.

### Reproducing the finite-graph checkpoint

The [first replay](VERIFICATION-FINITE.txt) covered 70 roots before the
tree-limit work. The original 75 source modules and three project files
are pinned by [FINITE-SHA256](lean/checkpoint/FINITE-SHA256). The original
entry point, audit and script are in `lean/checkpoint/`. For a separate
replay, run this from the archive root in a POSIX shell.

```sh
(
  set -eu
  cd lean
  shasum -a 256 -c checkpoint/FINITE-SHA256
  stage=$(mktemp -d)
  mkdir "$stage/Bethe"
  while read -r hash file; do
    cp "$file" "$stage/$file"
  done < checkpoint/FINITE-SHA256
  cp checkpoint/Release.lean checkpoint/Audit.lean checkpoint/verify.sh "$stage/"
  cd "$stage"
  ./verify.sh --cache --replay
)
```

The full replay includes the finite statements and their subsequent
extensions. It uses the project in `lean/` directly.

## Independent checks

The seven scripts use the Python standard library. They were tested with
Python 3.9.6 and 3.15.2 and use no external data. The formal proofs
do not depend on these computations.

| Script | Calculation |
| --- | --- |
| [constraint.py](checks/constraint.py) | Section 7.2. The unrestricted all-minus trial has exponentiated value 169/98, exceeding 3/2. |
| [degree_law.py](checks/degree_law.py) | Section 7.3. Exact branching and survival bounds for the two five-vertex bases, plus numerical message iteration on their universal covers. |
| [transition.py](checks/transition.py) | Section 7.4. Regular coexistence and the Ising transformation, then rational bounds for the mixed degree-4 and degree-5 example at q = 3. |
| [taylor.py](checks/taylor.py) | Proposition 12, equation (7.7). Exact coefficients by polynomial interpolation and 192 high-precision checks of the scaled deficit. |
| [finite_graphs.py](checks/finite_graphs.py) | All labeled simple graphs on one to four vertices and two multigraphs. Exact sums, insertion, two-sheet covers, Potts identities, numerical trial values, fixed-point enclosures and forest equalities. |
| [refinements.py](checks/refinements.py) | Proposition 14. Entropy, squared-ratio contraction and rational edge-table repair on deterministic grids. |
| [statements.py](checks/statements.py) | Checks 26 printed headers against the indexed Lean sources and tests README paths and declaration anchors. |

The finite tests use rational arithmetic for the partition sums and local
identities. Floating-point checks of scores and message iterations are
diagnostics. They do not certify global optimization or uniform rate constants.

For the mixed example, the trial excess is about 0.006619873823 at `w = 43/30`. It bounds the optimal excess from below. The transition lies in `[33/25, 43/30)`, strictly below the linear threshold `13/9`.

## Citation and rights

Amund S. Erichsen, *A Bethe formula for random clusters on locally tree-like graphs*, preprint, version 1.0.0, December 2026.
[doi:10.5281/zenodo.25382786](https://doi.org/10.5281/zenodo.25382786) · [GitHub release](https://github.com/aserich/math/releases/tag/bethe-v1.0.0)

Copyright © 2026 Amund S. Erichsen. All rights reserved in the manuscript and LaTeX sources.
The [MIT license](LICENSE-MIT.txt) applies only to the author's Lean source files,
Python scripts and shell scripts. Third-party dependencies retain their own licenses.
