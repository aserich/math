# Universal spatially coupled codes achieve the multiple-access capacity region under belief propagation

Amund S. Erichsen · amund.s.erichsen@proton.me

[Manuscript](capacity.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25421846) · [BibTeX](citation.bib) · [LaTeX source](tex/capacity.tex) · [Lean entry point](lean/Capacity/Main.lean) · [Verification record](VERIFICATION.txt)

Every subset of senders gives a belief-propagation fixed point whose
Bethe cost, measured from perfect decoding, is its Shannon slack.
The least slack is the optimum over all fixed points. With strict slack
on the nonempty subsets, a known boundary starts a decoding front.
This gives separate encoders and joint decoding for the full average-error
capacity region of a finite memoryless multiple-access channel.

## Reading the paper

The [introduction](tex/opening.tex) gives the XOR example, the three main results and the limitations on pages 1–3. The proof is self-contained.

- **Theorem A (p. 1)** identifies all minimizing fixed pairs, including ties. [Section 2](tex/binary.tex) builds the label channel. The [parity inequality](tex/parity.tex) and [subset average](tex/bethe.tex) give the optimum and explain why the uncoupled decoder can stall.
- **Theorems B and C (p. 2)** give capacity for one channel and uniform reliability on a compound class. For each accuracy the input design must be common to the class. The same data encoders work even when finite output alphabet sizes have no common bound. An error means any wrong message, averaged over independent uniform messages and channel noise. Boundary rates are limits along a sequence of lengths.
- **Proposition 1 and Corollary 2 (p. 2)** give the cost and the option to learn the channel from a short prefix on a specified finite output alphabet. The graph has linearly many incidences. The decoder has a nonuniform gate bound of N<sup>1+o(1)</sup> on each fixed output alphabet. A batch observation can require work exponential in the inverse gap. The punctured degree grows as a positive target rate tends to zero.
- [Section 3](tex/wave.tex) compares the front with its translate. [Section 4](tex/finite.tex) uses the finite lift and [shaping maps](tex/shaping.tex) to obtain block reliability. [Section 5](tex/universal.tex) selects one realization for all channels. [Section 6](tex/questions.tex) closes the main text on page 16.

| Appendix | Contents |
| --- | --- |
| [A](tex/lift.tex) | Matching, matrix construction and proof of Lemma 8. Averaging over the keys gives the exact tree law. For a fixed matching, adding pins cannot increase the bit error probability. |
| [B](tex/comparison.tex) | Shaping, output compression and the grid of channel tables. Proofs of Propositions 10 and 11. |
| [C](tex/complexity.tex) | Incidence count, integer precision and Boolean gate bounds. |
| [D](tex/boundary.tex) | Joint choice of the sequence and the [explicit rate and error scale](tex/scale.tex), including the scheduling lemma. |
| [E](tex/pilots.tex) | Training prefix for a receiver without the channel table. |
| [F](tex/conclusion.tex) | Converse for arbitrary joint decoders and the one-sender specialization. |
| [G](tex/certificate.tex) | Verification scope and five formal statements. |

## Check the archive and rebuild the PDF

Run these commands from the archive root. The [manifest](SHA256SUMS)
covers every distributed file except itself. On Linux, `sha256sum -c SHA256SUMS`
also works.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
build=$(mktemp -d)
(
  cd tex
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -file-line-error \
      -interaction=nonstopmode -output-directory="$build" capacity.tex
  done
)
cmp capacity.pdf "$build/capacity.pdf"
```

The reference build used TeX Live 2026, pdfTeX 1.40.29, LaTeX 2026-11-01,
`amsart` 2.20.6, PGF/TikZ 3.1.12 and Latin Modern 1.6.1.
Changing the engine, package versions or fonts can change the bytes.
The ordinary build reads only the supplied TeX inputs and the TeX
installation. It needs no bibliography processor, Python, data download or Lean.

### Full circuit counts

[The expanded circuit argument](tex/circuit-details.tex) gives the arithmetic,
likelihood lookup, prefix histogram and encoding costs. The following
build substitutes it for the short argument in Appendix C.3 and writes
a separate PDF. Its equation numbers may differ from the main article.

```sh
extended=$(mktemp -d)
(
  cd tex
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -file-line-error \
      -interaction=nonstopmode -output-directory="$extended" \
      -jobname=capacity-extended '\def\FullCircuits{1}\input{capacity.tex}'
  done
)
```

### Reproduce the density-evolution plot

Run `python3 checks/wave.py` from this directory. The [script](checks/wave.py)
uses only the Python standard library. It evaluates the two-user recursion
at 44 and 72 decimal digits, checks symmetry and monotonicity, and compares
all 512 six-decimal coordinates with [the plotted data](tex/wave-data.tex).
To regenerate the data separately, run
`python3 checks/wave.py --emit > "$build/wave-data.tex"`.
[Figure 3](tex/evolution.tex) uses a ring of 144 sections, a public interval
of 16, and erasure probability 1/10 on each of the three XOR coordinates.

| Round | 100 | 250 | 400 | 500 | 580 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Private sections with punctured erasure above 1/2 | 104 | 72 | 38 | 16 | 0 |

These are iterations of the density-evolution equations. They give no
finite-block guarantee at width 16. The other figures are drawn directly
in [binary.tex](tex/binary.tex), [windows.tex](tex/windows.tex) and
[lift.tex](tex/lift.tex).

## Verification scope

[VERIFICATION.txt](VERIFICATION.txt) preserves the original verification
log byte for byte. It records Lean 4.36.0, Lean4Lean and Nanoda accepting
the export, with 3,098 local logical declarations including 1,974 theorems.
The record covers 137 modules and 192 selected axiom reports. The
declaration closure uses only `propext`, `Classical.choice` and `Quot.sound`.
Lean4Lean's count of 41,971 includes dependencies. No Lean source was
changed and no proof was rebuilt or replayed when preparing this edition.

The checked sequence theorem gives convergence of rates, uniform decay
faster than any inverse power, and the graph, circuit and training
bounds along one sequence. The explicit diagonal in
[Section D.2](tex/scale.tex), including Lemma 16, is proved in the text. It uses uniform scheduling and physical-channel quantization
to give a rate loss of order at most `(log log N)^(-1/3)` and error
bounded by `exp(-(ln N)^2)` for large selected lengths. Neither those
specific rates of convergence nor the numerical profile in Figure 3
formed part of the recorded verification.

- [Printed definitions and statements](verification/statements.txt) include the enclosing parameters and types. The [declaration inventory](verification/declarations.tsv) gives every local logical name, kind, module and axiom set.
- [The common cut region](lean/Capacity/Converse.lean#L53) is `MAC.Shannon`. [MAC.Approachable](lean/Capacity/Main.lean#L73) allows arbitrary decoders with channel information. [MAC.CommonSequence](lean/Capacity/Main.lean#L145) fixes one receiver for each length.
- [MAC.CoupledSequence](lean/Capacity/Main.lean#L100) requires one data graph for both modes. In [MAC.Coupled.Bounds](lean/Capacity/Main.lean#L28), `n` is the sequence index. The output-alphabet cutoff concerns the supplied receiver's gate bound alone. The permitted gate count satisfies `gates^(n+1) ≤ length^(n+2)`.
- [Layout](lean/Capacity/Layout.lean#L12), its [slack](lean/Capacity/Layout.lean#L112) and the [fixed pairs and potential](lean/Capacity/Fixed.lean#L36) define the Bethe problem. [Net](lean/Capacity/Network.lean#L51) and [Steps](lean/Capacity/Propagation.lean#L40) describe the graph and round hypotheses.

<details>
<summary>Five exact Lean signatures with their enclosing parameters</summary>

All names below have prefix `Capacity.`. Each code block reproduces a
source header ending immediately before the proof assignment.
[The expanded statements](verification/statements.txt) show how Lean
binds the surrounding variables.

**MAC.joint_coding** · [source](lean/Capacity/Main.lean#L127)

The sender type `ι` is nonempty and finite with decidable equality.
`X : ι → Type` has finite fibers. `Y` is the training alphabet.

```lean
theorem joint_coding (F : Class X) (R : ι → ℝ) (Y : Type) [Fintype Y] [Nonempty Y] :
    (Approachable F R ↔ Shannon F R) ∧
    (CoupledSequence F R Y ↔ Shannon F R)
```

**MAC.joint_compound** · [source](lean/Capacity/Main.lean#L169)

The same sender and input parameters are in scope. Here `Y` is an
implicit finite nonempty type. `G` specifies the class of tables.

```lean
theorem joint_compound (G : Table X Y → Prop) (R : ι → ℝ) :
    (CommonSequence G R ↔ Shannon (tables G) R) ∧
    (CoupledSequence (tables G) R Y ↔ CommonSequence G R)
```

**Layout.optimum** · [source](lean/Capacity/Optimum.lean#L88)

Here `ι` is finite with decidable equality, `P : Layout ι` and
`Q : Ch P.Visible`. The equivalence describes every minimizer, including ties.

```lean
theorem optimum :
    ∃ S₀ : Finset ι, (∀ S, P.slack Q S₀ ≤ P.slack Q S) ∧
      IsLeast (Set.range (P.Ψ Q)) (P.H₀ + P.slack Q S₀) ∧
      ∀ t : P.Fixed Q, P.Ψ Q t = P.H₀ + P.slack Q S₀ ↔
        ∃ S : Finset ι, P.slack Q S = P.slack Q S₀ ∧ similar t.y (mask S) ∧
          similar t.x (P.send Q (mask S))
```

**Row.parity_check** · [source](lean/Capacity/Marginal.lean#L143)

`x` specifies the two incoming experiments. The local `T` is the
post-parity total correlation, written `𝒯` in the paper.

```lean
theorem parity_check (x : PairList) :
    let u := (Ch.rowView (incoming x) (false,0)).residual fair
    let v := (Ch.rowView (incoming x) (true,0)).residual fair
    let T := 16*u + 16*v - Ch.joint (incoming x)
    let Δ := T - (u+(1-u)*v)
    0 ≤ Δ ∧ (∀ q b,(1-(out x q).residual fair)*((out x b).residual fair)^2 ≤ 8192*Δ) ∧
    (Δ = 0 → (∀ b,out x b ≤ Ch.null B₂) ∨ ∀ b,Ch.full B₂ ≤ out x b)
```

**Net.random_code** · [source](lean/Capacity/Code.lean#L134)

Here `ι` is finite with decidable equality, `N : Net ι`, `M : ι → ℕ`
and `Q : Ch N.P.Visible`. In this header `N` means the network and
`M` the numbers of message bits. Both expectations belong to the
ensemble bound, before the simultaneous selection in Proposition 11.

```lean
theorem random_code (gen : ∀ K,N.Matrices K M) {δ : ℝ} {J T : ℕ}
    (hs : N.P.Steps δ N.F.w N.F.L J T) (hm : N.P.Meets Q δ)
    (s : ℕ) (ht : 4*(T+s) ≤ N.depth) :
    (FD.unif N.Keys).E (fun K ↦ (FD.unif N.Sheet).E fun d ↦
      (Code.mk K d (gen K)).failure Q (T+s)) ≤
    Fintype.card N.Loc * (N.P.C * (tailZ s/2))
```

</details>

## Paper-to-Lean index

The 24 entries below refer to the standard PDF. Lemma 8 collects the
three lift and risk statements proved separately in Appendix A.
Names are relative to `Capacity.`. The resolutions result is retained in
the formal development for independent use.

| Manuscript or supplement | Lean source |
| --- | --- |
| Theorem A and Section 2.5, minimum and all minimizing fixed pairs | [Layout.optimum](lean/Capacity/Optimum.lean#L88) |
| Theorems B and C, Proposition 1 and Corollary 2, one sequence for both receivers | [MAC.joint_coding](lean/Capacity/Main.lean#L127) |
| Corollary 2, one receiver chosen before the channel | [MAC.joint_compound](lean/Capacity/Main.lean#L169) |
| Equations (3)–(4), region in conditional output entropies | [MAC.explicit_region](lean/Capacity/Main.lean#L134) |
| Appendix F, common input law for a single sender | [DMC.common_sequence](lean/Capacity/Main.lean#L181) |
| Corollary 2 and Appendix F, learned single-sender sequence | [DMC.learned_sequence](lean/Capacity/Main.lean#L191) |
| Theorem B and Appendix F, approach to the single-channel endpoint | [DMC.endpoint_sequence](lean/Capacity/Main.lean#L219) |
| Lemma 3, parity inequality and equality case | [Row.parity_check](lean/Capacity/Marginal.lean#L143) |
| Equation (21), site, check and edge entropies | [Layout.siteCheckEdge_eq](lean/Capacity/Accounting.lean#L77), [Layout.entropy_maximum](lean/Capacity/Accounting.lean#L108) |
| Proposition 4, subset costs and stalled recursion | [Example.stalled](lean/Capacity/Example.lean#L134), [Example.cuts](lean/Capacity/Example.lean#L61), [Example.relative_cost](lean/Capacity/Example.lean#L80), [Example.stalled_replies](lean/Capacity/Example.lean#L141) |
| Formal supplement, increasing observation resolutions | [Layout.complete_optimum](lean/Capacity/Complete.lean#L32) |
| Lemma 5, one shift at a finite round | [Layout.shift_bound](lean/Capacity/Profiles.lean#L27) |
| Lemma 6, lower bound away from a fixed pair | [Layout.local_bound](lean/Capacity/Profiles.lean#L32) |
| Proposition 7, uniform entry and local decay | [Layout.ring_entry](lean/Capacity/Ring.lean#L122), [Layout.decay](lean/Capacity/Decay.lean#L38) |
| Lemmas 8 and 12, separation of all potential branches | [Lift.finite_lift](lean/Capacity/Walks.lean#L34) |
| Lemmas 8 and 13, exact tree law | [Net.tree_law](lean/Capacity/Profiles.lean#L44), [Net.exact_tree](lean/Capacity/Realize.lean#L109) |
| Lemmas 8 and 14, full beliefs with the pinned bits | [Net.Reveal.per_edge](lean/Capacity/PinRisk.lean#L22), [Net.Reveal.refines](lean/Capacity/Reveals.lean#L112) |
| Proposition 1, Section 4.2 and Appendix A, code image and parity matrix degrees | [Net.Code.graph](lean/Capacity/Shortening.lean#L64), [Net.regular](lean/Capacity/Tanner.lean#L109) |
| Section A.3, binary BP factorization | [Net.Code.belief_rule](lean/Capacity/BinaryBP.lean#L106) |
| Proposition 9, block error averaged over keys and translates | [Net.random_code](lean/Capacity/Code.lean#L134) |
| Proposition 10, separate shaping maps | [MAC.choose_shape](lean/Capacity/Shaping.lean#L37) |
| Proposition 11, simultaneous realization and ensemble tail | [Net.universal](lean/Capacity/Universal.lean#L105), [Net.ensemble](lean/Capacity/Universal.lean#L96) |
| Lemma 15, one-sided probability comparisons | [Ch.gain_input](lean/Capacity/Dominance.lean#L99), [Ch.gain_dominated](lean/Capacity/Dominance.lean#L81) |
| Proposition 17, pilot law and estimated-channel error | [MAC.Family.learning](lean/Capacity/Learning.lean#L45), [MAC.Family.pilot_law](lean/Capacity/Prefix.lean#L91) |

For Proposition 1 and Appendix C, see [integer arithmetic](lean/Capacity/Integer.lean),
[Boolean programs](lean/Capacity/Program.lean) and [execution](lean/Capacity/Execution.lean).
The [finite converse](lean/Capacity/Converse.lean#L32) and
[limit theorem](lean/Capacity/Limit.lean#L90) link these results to the
physical rates and errors.

## Optional independent verification

The [toolchain](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json)
pin Lean 4.36.0 and the dependency revisions, including Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Building the proofs requires
Elan, Git, Python 3 and the pinned dependencies. They are unnecessary
for reading the paper or inspecting the recorded statements. A first
build normally fetches the packages and Mathlib cache.

Use an extracted working copy for a fresh verification. From its root,
the following commands build the library and write new reports in a
temporary directory outside the release.

```sh
set -eu
reports=$(mktemp -d)
(
  cd lean
  lake exe cache get $(awk '/^public import Mathlib\./ {print $3}' Capacity/*.lean | sort -u)
  lake build Capacity
  lake env lean Audit.lean
)
python3 checks/formal.py --replay --reports "$reports"
```

The [verification driver](checks/formal.py) checks the pinned revisions
and rebuilds the project in a temporary directory. It audits declarations
with [Kernel.lean](checks/Kernel.lean), checks export coverage and invokes
`leanchecker`, `lean4lean` and `nanoda_bin`. The archive contains the
sources and reports. The full proof export can be regenerated by adding
`--keep-export "$reports/proofs.ndjson"` to the last command, with a
fresh destination. Its recorded SHA-256 digest is in
[VERIFICATION.txt](VERIFICATION.txt).

## Citation and rights

Amund S. Erichsen, *Universal spatially coupled codes achieve the multiple-access capacity region under belief propagation*, preprint, version 1.0.0, December 2026.
[doi:10.5281/zenodo.25421846](https://doi.org/10.5281/zenodo.25421846) · [GitHub release](https://github.com/aserich/math/releases/tag/capacity-v1.0.0)

Copyright © 2026 Amund S. Erichsen. All rights reserved in the manuscript and LaTeX sources.
The [MIT license](LICENSE-MIT.txt) applies only to the author's Lean source files,
Python scripts and shell scripts. Third-party dependencies retain their own licenses.
