# Readme

## Random-cluster models

How much of a large graph do we need to see to determine its pressure?
The first paper shows that the distributions of finite neighborhoods suffice
under a degree condition. The second gives an explicit variational formula
when those neighborhoods converge to a tree. The papers can be read independently.

### [The random-cluster pressure is local](cycles/cycles.pdf)

December 2026 · 11 pages · [Zenodo](https://doi.org/10.5281/zenodo.25382784) · [Proofs and reproduction guide](cycles/README.md) · [Lean index](cycles/lean/INDEX.tsv) · [Replay log](cycles/VERIFICATION.txt)

For every real $q>1$ and edge activity $w\ge 0$, bounded-degree graph
sequences with the same local limit have the same limiting pressure,
even when the limit contains cycles. At positive activity, local rules
that open edges in random order approximate the pressure with error
$O(s^{-1/3})$ at radius $s$.

### [A Bethe formula for random clusters on locally tree-like graphs](bethe/bethe.pdf)

December 2026 · 36 pages · [Zenodo](https://doi.org/10.5281/zenodo.25382786) · [Proofs and reproduction guide](bethe/README.md) · [Lean index](bethe/lean/INDEX.tsv) · [Replay log](bethe/VERIFICATION.txt)

For every real $q>1$, the normalized pressure on locally tree-like graphs
converges to a binary Bethe maximum on the limiting tree. Degrees may
have infinite mean. For $1<q<2$, removing the lower bound $1/q$ on the
distinguished color's marginal can give an incorrect answer.

## Sparse inference

### [Fixed-point selection for the Bethe free energy in sparse inference](selection/selection.pdf)

December 2026 · 38 pages · [Zenodo](https://doi.org/10.5281/zenodo.25385661) · [Proofs and reproduction guide](selection/README.md) · [Lean index](selection/lean/INDEX.tsv) · [Replay log](selection/VERIFICATION.txt)

How much does a sparse graph reveal about its hidden labels?
For stochastic block models with a fixed symmetric nonnegative rate matrix
and iid labels on a finite alphabet, the limiting conditional entropy per
vertex is the largest Bethe entropy among belief-propagation fixed points.
Maximizing over all trial laws can give too large a value. Starting the
recursion from either extreme can miss the maximum.

## Coding theory

### [The replica formula for irregular LDPC codes on symmetric channels](ldpc/ldpc.pdf)

December 2026 · 29 pages · [Zenodo](https://doi.org/10.5281/zenodo.25395019) · [Proofs and reproduction guide](ldpc/README.md) · [Lean index](ldpc/lean/INDEX.tsv) · [Replay log](ldpc/VERIFICATION.txt)

How much uncertainty remains about a codeword after transmission?
For bounded-degree irregular binary LDPC ensembles with one uniform
matching, the limiting expected conditional entropy per bit equals the
largest Bethe entropy among density-evolution fixed points. This holds
on every binary-input memoryless symmetric channel, including at the
decoding transition, with no parity restriction on the check degrees.

### [Bethe entropy on random lifts and factor graphs with prescribed degrees](sockets/sockets.pdf)

December 2026 · 40 pages · [Zenodo](https://doi.org/10.5281/zenodo.25394897) · [Proofs and reproduction guide](sockets/README.md) · [Lean index](sockets/lean/INDEX.tsv) · [Replay log](sockets/VERIFICATION.txt)

For random lifts and matchings with several edge types, the limiting
conditional entropy is the largest Bethe entropy among belief-propagation
fixed points. Three parity checks on two bits show that dropping the
fixed-point constraint can cost half a bit per variable. The paper also
bounds the MAP entropy threshold of the rate-1/2 AR4JA protograph.

### [Universal spatially coupled codes achieve the multiple-access capacity region under belief propagation](capacity/capacity.pdf)

December 2026 · 30 pages · [Zenodo](https://doi.org/10.5281/zenodo.25421846) · [Proofs and reproduction guide](capacity/README.md) · [Lean entry point](capacity/lean/Capacity/Main.lean) · [Replay log](capacity/VERIFICATION.txt)

Every subset of senders gives a belief-propagation fixed point whose Bethe
cost is its Shannon slack, and the least slack is the optimum over all fixed
points. With spatial coupling, separate encoders and joint belief propagation
achieve the full capacity region of a finite memoryless multiple-access
channel, uniformly over a compound class.

## Random constraint satisfaction

### [The satisfiability threshold for random uniquely extendable constraints](ue/ue.pdf)

December 2026 · 33 pages · [Zenodo](https://doi.org/10.5281/zenodo.25396701) · [Proofs and reproduction guide](ue/README.md) · [Lean index](ue/lean/INDEX.tsv) · [Replay log](ue/VERIFICATION.txt)

For every fixed arity k ≥ 3 and every finite alphabet of size at least two,
uniform random uniquely extendable constraints have the k-XORSAT threshold.
The same holds for any fixed mixture without a common constant solution.
When a common constant exists, the paper identifies a set on which every
solution is almost constant at fixed limiting densities above threshold.

### [Sparse random equations over finite abelian groups](rings/rings.pdf)

December 2026 · 34 pages · [Zenodo](https://doi.org/10.5281/zenodo.25428080) · [Proofs and reproduction guide](rings/README.md) · [Lean index](rings/lean/INDEX.tsv) · [Replay log](rings/VERIFICATION.txt)

A sparse random system of equations given by homomorphisms between finite
abelian groups has either a sublinear transition caused by a smallest
inconsistent tree, with an exact limiting probability, or a sharp linear
threshold given by a variational formula. For finite commutative rings
this proves a conjecture of Gao and Morrison. The threshold is never
below that of binary XORSAT, with an exact test for equality.

### [The satisfiability threshold for regular r-in-k occupation](occupation/occupation.pdf)

December 2026 · 24 pages · [Zenodo](https://doi.org/10.5281/zenodo.25428878) · [Proofs and reproduction guide](occupation/README.md) · [Lean index](occupation/lean/INDEX.tsv) · [Replay log](occupation/VERIFICATION.txt)

Every constraint must see exactly r marked variables among its k
neighbours. The threshold predicted by Zdeborová and Krzakala holds for
every r, on simple biregular graphs and in the configuration model. Every
solution marks the same number of variables, so an entropy bound is needed
on one side of the overlap only. Below the threshold the paper gives the
fluctuations, contiguity with the planted model and the dual statement
for r-factors of random regular hypergraphs.

## Spin glasses

### [A counterexample to the single Hamilton–Jacobi formula for vector spin glasses](hj/hj.pdf)

December 2026 · 17 pages · [Zenodo](https://doi.org/10.5281/zenodo.25398255) · [Proofs and reproduction guide](hj/README.md) · [Lean index](hj/lean/INDEX.tsv) · [Replay log](hj/VERIFICATION.txt)

For a six-state spin law in dimension three, the single Hamilton–Jacobi
equation strictly underestimates the corrected free energy at every system size.
Even with just two target laws, minimizing before evolution can give a
strictly smaller value than minimizing afterwards. A second example uses
three species of centered ternary spins.

### [Cavity fixed points and the Mézard–Parisi formula for diluted spin glasses](odd-spin/odd-spin.pdf)

December 2026 · 38 pages · [Zenodo](https://doi.org/10.5281/zenodo.25421389) · [Proofs and reproduction guide](odd-spin/README.md) · [Replay log](odd-spin/VERIFICATION.txt)

For every odd arity at least three, Panchenko's lower bound for the diluted
Ising spin glass is strict at suitable finite connectivity and positive
temperature. The limiting pressure is the least value of the Mézard–Parisi
functional among cavity fixed points. For even arity this agrees with the
unrestricted infimum. The Lean developments use Lean 4.36.0 and 4.34.1 and
include ported modules from OpenAI's Family 221 under Apache 2.0.

## Statistical matching

### [The ordinary assignment LP attains the matching threshold under weak Gaussian correlations](ordinary/ordinary.pdf)

December 2026 · 15 pages · [Zenodo](https://doi.org/10.5281/zenodo.25421807) · [Proofs and reproduction guide](ordinary/README.md) · [Lean index](ordinary/lean/INDEX.tsv) · [Replay log](ordinary/VERIFICATION.txt)

For a fixed number of weakly correlated Gaussian views with known covariance,
the ordinary assignment LP recovers every match when the mutual information
across every cut is at least (2+ε) log n. This closes the gap left by the
half-edge dual certificate. A swap of two objects gives the sharp stability
margin even among fractional competitors.

## Verification

Each directory is a standalone package with a manuscript, LaTeX sources,
a Lean 4.36.0 project, replay logs, computational checks and a SHA-256 manifest.
The formal appendices describe the exact statements checked by Lean, Lean4Lean
and Nanoda, including where the written argument takes a different route.

To check the files from the repository root, run

```sh
(cd cycles && shasum -a 256 -c SHA256SUMS)
(cd bethe && shasum -a 256 -c SHA256SUMS)
(cd selection && shasum -a 256 -c SHA256SUMS)
(cd ldpc && shasum -a 256 -c SHA256SUMS)
(cd sockets && shasum -a 256 -c SHA256SUMS)
(cd ue && shasum -a 256 -c SHA256SUMS)
(cd hj && shasum -a 256 -c SHA256SUMS)
(cd odd-spin && shasum -a 256 -c SHA256SUMS)
(cd ordinary && shasum -a 256 -c SHA256SUMS)
(cd capacity && shasum -a 256 -c SHA256SUMS)
(cd rings && shasum -a 256 -c SHA256SUMS)
(cd occupation && shasum -a 256 -c SHA256SUMS)
```

## Versions and citations

Each paper is released as a tagged version with its own DOI on Zenodo. Corrections and revisions are published as new versions, and earlier versions remain available.

To cite a paper, use the BibTeX entry in its directory. To report an error, open an issue.
