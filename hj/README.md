# A counterexample to the single Hamilton–Jacobi formula for vector spin glasses

Amund S. Erichsen · amund.s.erichsen@proton.me

[Read the paper](hj.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25398255) · [BibTeX](citation.bib)

The paper gives two counterexamples to a proposed formula for
the limiting corrected free energy. Figure 1 on page 3 shows why restarting
the evolution between two competing populations improves the bound.
The argument uses strongly unequal prior weights. A counterexample
with comparable weights remains open.

| Result | Where to read the proof | Verification scope |
|---|---|---|
| Theorem 1.1, six coordinate spins | Sections 2–3.2 | The finite-size grid gap is certified under the two grid hypotheses below. |
| Theorem 1.2, three species of centered ternary spins | Section 4, via Proposition 4.1 and the scalar reduction in Section 4.4 | Proved in the paper. |
| Corollary 1.3, two target distributions already suffice for strict noncommutation | Section 3.5 | Written proof using the constrained formula of Chen, Ho and Issa. |
| Concentration and scale of the physical free energy | Section 3.3 | Proved in the paper. |
| Proposition 3.1, robustness and a gap of at least $10^{-8}$ | Section 3.4 | Proved in the paper, beyond the certified parameter range. |
| Grid conventions, path limit and boundary contacts | Appendix A | Uses the external viscosity theory cited there. |

Appendix A gives the passage to the path equation. Appendix B maps the
proofs to the formal statements, including the precise grid assumptions
and differences between the analytical and formal arguments. The paper
can be read independently of the archive.

## Reproduce the checks

Use Python 3.11 or later with the standard library, a POSIX shell and
pdfLaTeX. From the archive root run

```sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/run.py
```

The manifest covers every supplied file except itself. The runner checks
the following, then invokes `./build.sh --check` for a clean three-pass
build and byte comparison. Use `./build.sh` alone to replace the PDF.

- [Bounds](checks/bounds.py) uses exact fractions for the margins and high-precision
  quadrature for the one-sign estimates.
- [Small systems](checks/finite.py) compares Gaussian coefficient products
  and covariances for every pair of configurations, then sums configurations
  directly and by patterns for three disorder samples at each size. It goes
  up to three six-state sites and two ternary columns. Moderate parameters
  exercise these identities without cancellation from the extreme priors.
- [Grid checks](checks/grids.py) compares tilted gradients with finite differences
  and tests the bias bound on paths with off-diagonal entries.
- [Statement checks](checks/statements.py) compares the printed source excerpts,
  index, README links and recorded replay data. [Reference checks](checks/references.py)
  validates internal references and citation keys.

The numerical checks are supplementary. No proof depends on quadrature.
The runner reads the kernel log. To execute the kernels use the separate
instructions below.

The reference build used TeX Live 2026, pdfTeX 1.40.29, LaTeX 2026-11-01,
`amsart` 2.20.6, PGF/TikZ 3.1.12 and Latin Modern. Matching these versions
and fonts matters for byte identity. Figure 1 is drawn directly in
`tex/setting.tex`. The build needs no separate graphics, external data or
bibliography processor.

## Six-state certificate

`lean/OddSpin/HjPhysicalLimit.lean` declares `OddSpin.HJ.strict_at_every_size`
and `OddSpin.HJ.hj_false`. The 34 HJ modules form the full local import tree.
The package pins Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

This is a standalone Lake package. The `OddSpin.HJ` namespace preserves the
original module names. No companion source tree is required. With Elan,
Git and access to the pinned dependencies, run

```sh
cd lean
./verify.sh --cache
```

The script requests the needed Mathlib cache, runs plain `lake build` and
audits [all 198 roots](lean/INDEX.tsv) against
[Audit.lean](lean/Audit.lean). Omit `--cache` if dependencies are ready.
For the additional export and replay run `./verify.sh --cache --replay`
from the same directory. This needs Python 3, `shasum` and compatible
`leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin` executables in
`$(lean --print-prefix)/bin`. Their hashes appear in the
[standalone verification log](VERIFICATION.txt). Build and replay files
stay under `.lake/` and are excluded from the archive.

All three checkers accepted the same HJ export. Lean4Lean checked 52,128
declarations including dependencies. The release log records the SHA-256
of the replayed export as
`3dcc6320c5c1009595f0397f9c0940b9dffe6fbd3ac7d2077de185d427b84f7c`.
The only exported axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What the two Lean theorems assume

For the six-state example, `strict_at_every_size` gives the gap $b^2/100$
for every positive system size and grid size, with $0<b\le 10^{-6}$ and
$\rho=b^{12}$. At $b=10^{-6}$, `hj_false` rules out a common limit along
$N=n$, $K=n+1$. Neither theorem assumes that the two limits exist.
Both require `StartsAt` and `GridSubsolution`. Appendix B relates these
to the viscosity solution using Appendix A, in particular Lemma A.1.
Existence and identification of the limits are external to the certificate.

The archived axiom reports for both results list only `propext`,
`Classical.choice` and `Quot.sound`.

- [HjPaths.lean](lean/OddSpin/HjPaths.lean) defines `PointK` as a subtype
  of matrix paths. The local maxima use the relative topology of that space.
- [HjTower.lean](lean/OddSpin/HjTower.lean) defines `psi`. Equal paths give
  equal covariance increments, hence the same Gaussian recursion. Appendix B
  gives this argument for all representations, including singular ones.
- [HjPhysicalLimit.lean](lean/OddSpin/HjPhysicalLimit.lean) contains
  `logSum_integrable` for `fullLog`. In `value_eq`, the logarithm in
  `literalFreeEnergy` is rewritten pointwise as this integrable function
  plus a constant. The proof uses integrability of both summands.
- [HjProfile.lean](lean/OddSpin/HjProfile.lean) fixes `ρ = b^12` and
  `κ = 3b²/2`. The certificate uses the fractional moment exponent
  $b^3$ and coefficient $320$. Section 3 uses $b^3/10$ and $8/3$
  so the same estimates apply in Proposition 3.1.

<details>
<summary>Exact theorem signatures, parameters, grid hypotheses and free energy</summary>

The excerpts below are copied from namespace `OddSpin.HJ`. In the grid
definitions, `K` is a natural number with a `NeZero K` instance.
The linked modules supply the enclosing variables, notation and imports.

[HjPhysicalLimit.lean](lean/OddSpin/HjPhysicalLimit.lean#L59)

```lean
variable {K : ℕ} [NeZero K] {N : ℕ} {b : ℝ} {f : ℝ → PointK K → ℝ}

theorem strict_at_every_size (hb : Small b) (hN : 0 < N) (hf : GridSubsolution b f)
    (h0 : StartsAt b f) :
    f 1 (originK K) + b^2/100 ≤ literalFreeEnergy N b

theorem hj_false
    (F : (n : ℕ) → ℝ → PointK (n+1) → ℝ)
    (hf : ∀ n, GridSubsolution (1/1000000) (F n))
    (h0 : ∀ n, StartsAt (1/1000000) (F n)) :
    ¬ ∃ a : ℝ, Tendsto (fun n => F n 1 (originK (n+1))) atTop (𝓝 a) ∧
      Tendsto (fun n => literalFreeEnergy n (1/1000000)) atTop (𝓝 a)
```

[HjProfile.lean](lean/OddSpin/HjProfile.lean)

```lean
structure Small (b : ℝ) : Prop where
  pos : 0 < b
  bound : b ≤ 1/1000000
```

[HjInitial.lean](lean/OddSpin/HjInitial.lean)

```lean
def StartsAt (b : ℝ) (f : ℝ → PointK K → ℝ) :=
  ∀ C : Stack K, f 0 (present C) = psi b C
```

[HjEquation.lean](lean/OddSpin/HjEquation.lean)

```lean
structure GridSubsolution (b : ℝ) (f : ℝ → PointK K → ℝ) : Prop where
  cont : Continuous (Function.uncurry f)
  bounded : ∃ L : ℝ, 0 ≤ L ∧ ∀ t, 0 ≤ t → ∀ q, f t q ≤ f 0 q + L*t
  viscosity : ∀ τ t : ℝ, 0 ≤ τ → 0 < t → ∀ (q : PointK K) (φ : ℝ × Diags K → ℝ)
      (d : ℝ) (p : Diags K), ContDiffAt ℝ 2 φ (t,diagonal q) →
      HasDerivAt (fun s => φ (s,diagonal q)) d t →
      gradientAt φ t (diagonal q) p → increasing p →
      IsLocalMax (fun a : ℝ × PointK K => f (τ+a.1) a.2 -
        φ (a.1,diagonal a.2)) (t,q) → d ≤ hamK b p
```

[HjPhysicalLimit.lean](lean/OddSpin/HjPhysicalLimit.lean)

```lean
def literalFreeEnergy (N : ℕ) (b : ℝ) :=
  -(∫ w, log (siteSum b w) ∂disorder N)/(N:ℝ)
```

</details>

## Proof details specific to the certificate

<details>
<summary>The physical free energy and the coefficient 320</summary>

[`gramAt_eq`](lean/OddSpin/HjModel.lean#L29) checks the coefficient inner product
$2N\xi(R)$. With independent standard normal coordinates this is the covariance
of the random exponents. The bijection
[`sixEquiv`](lean/OddSpin/HjSix.lean#L61) groups the configurations by
pattern. The Gaussian fields may have zero variance.
[`signs_integrated`](lean/OddSpin/HjReduction.lean#L19) sums over the
free signs. The integrability and equality statements in
[HjPhysicalLimit.lean](lean/OddSpin/HjPhysicalLimit.lean#L29) identify
the resulting expression with the expected logarithm of the full
partition sum, including its normalization.

For the estimate used in [HjField.lean](lean/OddSpin/HjField.lean#L53)
take $0\le r\le 1/2$, $d=e^r-1$ and
$J_r=\cosh(\sqrt{2r}\,G)-1$ with $G$ standard normal. Then
$r\le d\le 2r\le 1$ and $\mathbb E J_r=d$. Gaussian exponential moments give

$$
\mathbb E J_r^2=3d^2+2d^3+d^4/2,\qquad
\mathbb E J_r^3=\frac{(1+d)^9-6(1+d)^4+15(1+d)-10}{4}\le120d^3 .
$$

The numerator starts at degree three and has nonnegative coefficients
summing to $436$. Using $\log(1+x)\le x-x^2/2+x^3/3$ for $x\ge0$
and $r=\log(1+d)\ge d-d^2/2$ gives

$$
g(r)=r-\mathbb E\log(1+J_r)
\ge d^2-40d^3\ge r^2-320r^3 .
$$

For the global upper bound $g(r)\le r^2$,
[`gaussian_quadratic`](lean/OddSpin/HjQuadratic.lean#L78) uses
$\log\cosh s\ge s^2/2-s^4/12$ and the second and fourth Gaussian
moments. The fractional moment and the sum over patterns are part
of the certificate. The two-well localization estimate in Section 3.3
is a consequence proved in the paper.

</details>

<details>
<summary>Comparison inside the certificate</summary>

Section 2 uses comparison on the interior of the cone, as in [CHI, Lemma 5.5] and [CX, Theorem 2.2(1)].
The certificate instead proves a comparison for the particular functions
it needs. Write

$$
X_i=\frac{\rho}{K}\sum_j(q_j)_{ii}\quad (i=1,2),\qquad
z=(q_K)_{33},\qquad S=1+X_1+X_2+z .
$$

Sublevels of $S$ are compact. The diagonal bounds control all entries
of each positive semidefinite matrix. The lemma
[`initial_from_recursion`](lean/OddSpin/HjInitial.lean#L38) gives

$$
 f_K(0,q)\le\log\mathcal Z+g(z),\qquad
 f_K(0,q)\le\log\mathcal Z-c_i+\log 2+X_i/\rho\quad (i=1,2).
$$

For the first bound Jensen's inequality replaces each positive-exponent
step by an ordinary expectation, leaving a Gaussian of variance $2z$ on
the third axis. The other two bounds use Gaussian exponential moments.
For a test in $(X_1,X_2,z)$ with nonnegative derivatives $(u,v,w)$, the
lifted gradient at level $j$ has diagonal
$(\rho u,\rho v,Kw\mathbf 1_{\{j=K\}})$. It belongs to $\mathcal Q^K$.
There the grid Hamiltonian equals $(u+v)^2+\kappa uv+buw$.
This is the reduction in
[`projected_subsolution`](lean/OddSpin/HjCounterexample.lean#L14).

The comparison in [`evolve`](lean/OddSpin/HjComparison.lean#L96)
uses the exact solutions

$$
uX_1+vX_2+(z+but)^2+c(z+but)+k+t\big((u+v)^2+\kappa uv\big),
\qquad u+v=1,\quad u,v\ge0,\quad 0\le c\le2 .
$$

To make the comparison strict, add
$\varepsilon e^{64t}S^2+\varepsilon/(2-t)$ on $0\le t<2$,
with $0<\varepsilon e^{128}\le1$. Each spatial derivative increases by
$d=2\varepsilon e^{64t}S\le 2S$. With $w=2(z+but)+c\le6S$, the
Hamiltonian increases by

$$
4d+4d^2+\kappa(d+d^2)+b\big((u+w)d+d^2\big)
\le (6+6S)d+6d^2\le24Sd .
$$

The added time derivative is $32Sd+\varepsilon/(2-t)^2$. The first-axis
estimate at time zero and linear growth in time bound the subsolution by
a constant times $S$ on $[0,3]$. The penalty and compact sublevels
therefore localize any positive maximum. Initial ordering excludes
$t=0$, and the subsolution test contradicts the strict inequality at
$t>0$. Letting $\varepsilon$ decrease to zero gives comparison up to
time one, also after a time shift of at most one.

Using $g(z)\le z^2$ in the weighted initial bounds gives the two choices
$u=1,0$ with $c=0$ and respective constants $k=C-b^2,C$, where
$C=\log\mathcal Z-2+\rho\log 2$. At time $3/4$ their average has
$u=v=1/2$, $c=3b/4$ and $k=C+3/4-b^2/2+9b^2/32$.
The [restart and endpoint identities](lean/OddSpin/HjGap.lean#L27)
then give (1.5a) after the last quarter of the evolution.

</details>

<details>
<summary>Two additional robustness observations, outside the certificate</summary>

At the parameters of Theorem 1.1, keep the signs symmetric on each axis.
If the three log axis probabilities change by at most $\eta<b^2/200$,
comparison of the integrands changes $F_N(1)$ and the initial function
by at most $\eta$ each. The comparison in [CHI, Lemma 5.5] propagates
the latter bound on every grid, leaving a gap of at least $b^2/100-2\eta>0$.

For $t=d=1$ and $\rho=b^{12}$, any fixed $1<\gamma<2$ works for sufficiently
small $b$. With $\kappa=\gamma b^2$, the physical estimate needs only
$B\le5$ for $n\le2$ and $\kappa\ge b^2$. Choosing $s=(2-\gamma)/2$ in
Section 1.3 gives a gap of at least
$b^2(2-\gamma)^2/16-36\theta-\rho\log 2$ with $\theta=b^3/10$.
The positive quadratic term dominates as $b$ decreases to zero.

</details>

## Citation and rights

Amund S. Erichsen, *A counterexample to the single Hamilton–Jacobi formula for vector spin glasses*, preprint, version 1.0.0, December 2026.
[doi:10.5281/zenodo.25398255](https://doi.org/10.5281/zenodo.25398255) · [GitHub release](https://github.com/aserich/math/releases/tag/hj-v1.0.0)

Copyright © 2026 Amund S. Erichsen. All rights reserved in the manuscript and LaTeX sources.
The [MIT license](LICENSE-MIT.txt) applies only to the author's Lean source files,
Python scripts and shell scripts. Third-party dependencies retain their own licenses.
