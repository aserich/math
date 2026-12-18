# The satisfiability threshold for random uniquely extendable constraints

Amund S. Erichsen · [amund.s.erichsen@proton.me](mailto:amund.s.erichsen@proton.me)

[Read the paper](ue.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25396701) · [BibTeX](citation.bib) · [LaTeX source](tex/ue.tex) · [Theorem index](lean/INDEX.tsv) · [Verification log](VERIFICATION.txt)

[The threshold theorem](ue.pdf#page=1) gives the $k$-XORSAT threshold
for arity $k ≥ 3$ in the uniform simple model and any fixed mixture of uniquely
extendable predicates with no common constant solution. Each clause
determines one missing slot. A fractional orientation lets us count that
saving even when the dependencies form cycles.

## Reading the paper

- [Theorem 2 and Corollaries 3–4](ue.pdf#page=2) give the count, random-location marginals, simple-model transfer and a uniform $2/9$ agreement gap above threshold in the presence of a common constant.
- The [conjecture table and proof strategy](ue.pdf#page=3) explain the scope and why an orientation alone does not count solutions. [Section 3](ue.pdf#page=5) connects the threshold with the maximum excess.
- [The complete orbit](ue.pdf#page=9) follows two ternary clauses through all 48 permitted rewirings. [Lemma 14](ue.pdf#page=10) bounds the count after rewiring. [Sections 7–8](ue.pdf#page=12) apply the bound to pairs below threshold and a common set above it.
- [Proposition 19](ue.pdf#page=17) identifies that set from the unmarked hypergraph at a fixed limiting density above threshold. It gives the sharp limiting fraction as the error tolerance goes to zero and the exact limiting agreement excess $(1-1/q)p_0^2$. The [open questions](ue.pdf#page=20) include the critical window and rates.
- [Appendix A](ue.pdf#page=21) proves the excess and size limits. [Appendix B](ue.pdf#page=26) gives a noncommutative example in which rewiring changes the count.

## Reading the formal statements

[Appendix C](ue.pdf#page=27) explains where the mathematical presentation
and formal proof differ. The [index](lean/INDEX.tsv) records inclusive line
ranges in the source files relative to `lean/`, as reported by Lean for all
956 audited theorem declarations.

| Result | Lean entry points |
| --- | --- |
| Theorem 1, all three sampling rules | [`UE.Partial.threshold`](lean/UE/AllModels.lean#L95), [`UE.Partial.uniform_threshold`](lean/UE/AllModels.lean#L116) |
| Theorem 2, fixed margins and convergent densities | [`UE.Statement.universal`](lean/UE/Statement.lean#L52), [`UE.Predicate.density_limit`](lean/UE/Predicate.lean#L10), [`UE.Partial.lower_all`](lean/UE/AllModels.lean#L50), [`UE.Partial.upper_all`](lean/UE/AllModels.lean#L71) |
| Corollary 3, simple hypergraphs and the uniform catalogue | [`UE.Partial.simple_low`](lean/UE/MarkedGraph.lean#L90), [`UE.Partial.simple_high`](lean/UE/MarkedGraph.lean#L109), [`UE.Partial.all_orders`](lean/UE/MarkedGraph.lean#L85), [`UE.Partial.uniform_invariant`](lean/UE/AllModels.lean#L37), [`UE.Statement.connamacher_molloy`](lean/UE/SimpleStatement.lean#L51) |
| Corollary 4, both inequalities and one-location sharpness | [`UE.Statement.agreement`](lean/UE/Conjectures.lean#L16), [`UE.Statement.two_ninths`](lean/Diagonal/Statement.lean#L37), [`UE.Diagonal.diagonal_gap`](lean/Diagonal/Equality.lean#L38), [`UE.Statement.parity_one`](lean/Diagonal/Parity.lean#L53) |
| Gao–Morrison mean degree and the fixed-margin threshold | [`UE.Predicate.gao_morrison`](lean/UE/DegreeConvention.lean#L82), [`UE.Predicate.clause_density`](lean/UE/Conjectures.lean#L39), [`UE.Predicate.threshold_degrees`](lean/UE/Conjectures.lean#L47) |
| Binary parity and ordered products in finite groups | [`UE.Predicate.binary_parity`](lean/UE/Predicate.lean#L43), [`UE.Predicate.product_ue`](lean/UE/Groups.lean#L13), [`UE.Predicate.group_threshold`](lean/UE/Groups.lean#L39) |
| Finite-field specialization and rank | [`UE.FieldRows.normalized_rank`](lean/UE/FiniteField.lean#L64), [`UE.FieldRows.full_rank`](lean/UE/FiniteField.lean#L97) |
| Two random positions, above and below threshold | [`UE.location_limit`](lean/UE/SampledLocations.lean#L54), [`UE.averaged_words`](lean/UE/SampledLocations.lean#L91), [`UE.Predicate.two_location_limit`](lean/UE/Conjectures.lean#L67), [`UE.Predicate.two_location_gap`](lean/UE/Conjectures.lean#L112) |
| Normalized count under peeling | [`UE.Peel.leaf_invariant`](lean/UE/Peeling.lean#L93), [`UE.Peel.isolated_invariant`](lean/UE/Peeling.lean#L84) |
| Orientation, excess and Proposition 5, including (3) | [`UE.deficiency`](lean/UE/Orientation.lean#L73), [`UE.fully_orientable`](lean/UE/Orientation.lean#L87), [`UE.excess_L1`](lean/UE/Excess.lean#L114), [`UE.limiting_excess`](lean/UE/ExcessStatement.lean#L20), [`UE.excess_probability`](lean/UE/Excess.lean#L133), [`UE.excess_zero_iff`](lean/UE/Excess.lean#L46) |
| Lemmas 6–8, largest maximizing set and change of capacity | [`UE.peak_step`](lean/UE/Hall.lean#L70), [`UE.top_mono`](lean/UE/Hall.lean#L59), [`UE.conditional_step`](lean/UE/RowGrowth.lean#L145), [`UE.backbone_limit`](lean/UE/Backbone.lean#L116), [`UE.capacity_test`](lean/UE/Backbone.lean#L138), [`UE.capacity_probability`](lean/UE/Backbone.lean#L146) |
| Lemmas 9–10, containment and slack | [`UE.planted_domination`](lean/UE/Monochrome.lean#L28), [`UE.low_hall`](lean/UE/LowHall.lean#L17) |
| Fractional allocation, Lemma 11 and the size of the record alphabet | [`UE.Allocation.minimum_overload`](lean/UE/Balanced.lean#L162), [`UE.Market.pick_first`](lean/UE/Market.lean#L43), [`UE.Market.bounded_cut`](lean/UE/RecordedPrices.lean#L85), [`UE.Market.record_bound`](lean/UE/RecordedPrices.lean#L76) |
| Lemmas 12–13, typical tables and rewiring | [`UE.budget_choice`](lean/UE/Tune.lean#L38), [`UE.Respects.paid`](lean/UE/Preserve.lean#L62), [`UE.orbit_average`](lean/UE/Orbit.lean#L68) |
| Lemma 14 and Corollary 15, including (11) and (15) | [`UE.profile_identity`](lean/UE/ExactProfile.lean#L53), [`UE.tariff_log`](lean/UE/CountingError.lean#L65), [`UE.type_bound`](lean/UE/CountingError.lean#L104), [`UE.internal_bound`](lean/UE/CountingError.lean#L115) |
| Parity examples and the untruncated second moment | [`UE.Parity.biased_expectation`](lean/UE/MarkedParity.lean#L47), [`UE.Parity.second_moment`](lean/UE/MarkedParity.lean#L145), [`UE.Parity.subcritical_growth`](lean/UE/ParityGrowth.lean#L80) |
| Propositions 16–17, type control and random locations | [`UE.risk_control`](lean/UE/Controlled.lean#L31), [`UE.satisfactory`](lean/UE/Local.lean#L58), [`UE.mean_tv`](lean/UE/SampledLocations.lean#L70) |
| Proposition 18 and the extension to at most one completion | [`UE.rigidity`](lean/UE/Rigid.lean#L71), [`UE.Partial.rigidity`](lean/UE/PartialThreshold.lean#L64), [`UE.Partial.empty_failure`](lean/UE/Peeling.lean#L17) |
| Proposition 19, canonical set, exact agreement and exceptions | [`UE.Repair.canonical_limit`](lean/UE/Coverage.lean#L90), [`UE.Fibre.all_models`](lean/UE/FibreModels.lean#L68), [`UE.Fibre.observed_fin`](lean/UE/FibreModels.lean#L15), [`UE.Parity.sharpness`](lean/UE/ParitySharp.lean#L71), [`UE.Cycle.exceptions_needed`](lean/UE/WitnessPairs.lean#L183) |
| Appendix A, comparison and maximizing branch | [`UE.volume_plane`](lean/UE/Plane.lean#L32), [`UE.volume_bound`](lean/UE/RoofBound.lean#L17), [`UE.unique_fraction`](lean/UE/Excess.lean#L53), [`UE.minimum_ratio`](lean/UE/ExcessStatement.lean#L36), [`UE.maximal_branch`](lean/UE/ExcessStatement.lean#L45), [`UE.iteration_limit`](lean/UE/ExcessStatement.lean#L68) |
| Arity-three threshold and fraction bounds | [`UE.Statement.cubic`](lean/UE/Bracket.lean#L26), [`UE.Predicate.intermediate`](lean/UE/CubicBounds.lean#L23), [`UE.cubic_fractions`](lean/UE/ExcessStatement.lean#L101) |
| Appendix B, the two wirings and all 720 permutations | [`UE.Wiring.example_original`](lean/UE/SixSymbols.lean#L160), [`UE.Wiring.example_swapped`](lean/UE/SixSymbols.lean#L163), [`UE.Wiring.one_round`](lean/UE/SixSymbols.lean#L170), [`UE.Wiring.enumeration`](lean/UE/WiringCount.lean#L76) |

In `universal` the flag `d` is a proposition. With `True` the sampled row
is an ordered injection. With `False` each slot is drawn independently.
Rows can repeat in both cases. The finite sum in `probability` gives the
mass of the failure event. For `n ≥ k` both row spaces are nonempty.
[`UE.finite_probability`](lean/UE/UniformRows.lean#L58) and
[`UE.Statement.read_event`](lean/UE/Statement.lean#L41) relate this sum to
the product law used in the proof. A mark of zero mass does not constrain
the set of common constants. [`UE.unsolvable`](lean/UE/Threshold.lean#L50)
covers the case where that set is empty above threshold.
[`UE.always_satisfies`](lean/UE/Constant.lean#L17) shows that the
failure probability of a supported common constant is zero at every size.

The quantifier over `m` comes after the cutoff on `n`. Below the threshold
the success event includes `D.Nonempty`. The quantity `averageTV` averages
over ordered lists of locations with replacement. It takes the value $1/2$ for the empty solution list at positive size. Above the threshold, one
set `S` must work for all solutions, but the constant may depend on the
solution. The upper clause of `universal` records only the strict upper endpoint. In `upper_all` the cutoff $c_+$ lies strictly between
$\alpha_k$ and $g(y)$. The same cutoff and the same lower bound on $n$
work for both row laws and for simple hypergraphs whenever `m ≤ n.choose k`.
[`models`](lean/UE/AllModels.lean#L18) combines these sampling rules.
In the simple model the slots are ordered independently and uniformly.
If the mark law is invariant under slot permutations, any order fixed
before drawing the marks works as well.

The hypotheses have concrete instances. For example, over the two-element
group take the two parity equations with equal weights. Each slot has a
unique completion and no constant satisfies both equations. For a common
constant take the homogeneous equation alone. [`UE.Statement.location`](lean/UE/Statement.lean#L15)
establishes the required positive root for each arity at least three.

<details>
<summary>Exact Lean declarations for Theorem 2 and the uniform case of Corollary 3, including the probability and marginal definitions</summary>

The following excerpts are copied verbatim from [Statement.lean](lean/UE/Statement.lean)
and [SimpleStatement.lean](lean/UE/SimpleStatement.lean). They share the
namespace `UE.Statement`. The source files provide the imports, intermediate
lemmas and enclosing sections.

**Independent rows**

```lean
namespace UE
open Real Finset Filter Topology
noncomputable section

namespace Statement
open scoped Classical
variable {A M : Type} [Fintype A] [Fintype M] [DecidableEq A] [Nonempty A] {k n m : ℕ}

def g (k : ℕ) (z : ℝ) := z / (k * (1 - exp (-z))^(k-1))

abbrev Instance (M : Type) (n m k : ℕ) := (Fin m → Fin k → Fin n) × (Fin m → M)

def solutions (R : M → (Fin k → A) → Prop) (X : Instance M n m k) :=
  univ.filter (fun z : Fin n → A => ∀ i, R (X.2 i) (z ∘ X.1 i))

/-- If d holds, each ordered row has distinct entries. Otherwise every row is allowed. -/
def probability (weight : M → ℝ) (R : M → (Fin k → A) → Prop) (d : Prop) (n m : ℕ)
    (H : Finset (Fin n → A) → Prop) :=
  let U := univ.filter (fun u : Fin k → Fin n => d → Function.Injective u)
  ∑ X ∈ univ.filter (fun X : Instance M n m k => H (solutions R X)), ∏ i,
    (if X.1 i ∈ U then (U.card:ℝ)⁻¹ else 0) * weight (X.2 i)

/-- Total variation averaged over ordered lists of l uniform locations. -/
def averageTV (D : Finset (Fin n → A)) (l : ℕ) :=
  (∑ I : Fin l → Fin n, (∑ v : Fin l → A,
    |((D.filter (fun z => z ∘ I = v)).card:ℝ) / D.card - ((Fintype.card A:ℝ)^l)⁻¹|) / 2) /
      (n:ℝ)^l

theorem universal (hk : 3 ≤ k) (weight : M → ℝ) (hn : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (R : M → (Fin k → A) → Prop)
    (hu : ∀ i j x, ∃! a, R i (Function.update x j a))
    {z : ℝ} (hz : 0 < z) (he : z*(exp z-1)/(exp z-1-z) = k)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∀ a : ℝ, 0 ≤ a → a < g k z → ∀ l : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ a*n → ∀ d,
        probability weight R d n m (fun D => ¬(D.Nonempty ∧
          |(D.card:ℝ)*(Fintype.card A:ℝ)^m/(Fintype.card A:ℝ)^n - 1| ≤ ε ∧
          averageTV D l ≤ ε)) ≤ δ) ∧
    (∀ y > z, ∀ p : ℝ, 0 < p → p < 1 - exp (-y) →
      ∃ c < g k y, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, c*n ≤ (m:ℝ) → ∀ d,
        probability weight R d n m (fun D => ¬∃ S : Finset (Fin n), p*n ≤ (S.card:ℝ) ∧
          ∀ x ∈ D, ∃ a : A, (∀ i, 0 < weight i → R i (fun _ => a)) ∧
          (S.card:ℝ) ≤ (S.filter (fun j => x j = a)).card + ε*n) ≤ δ) := by
  let W : Rules A M k := ⟨⟨weight,hn,hs⟩,R,hu⟩
  constructor
  · intro a h0 ha l
    have h := inspect_low W hk hz he h0 ha l hε hδ
    simp only [read_event] at h
    exact h
  · intro y hy p hp hp'
    have h := inspect_high W hk hz he hy hp hp' hε hδ
    simp only [read_event] at h
    exact h
```

**Uniform simple hypergraph**

```lean
variable {n m k q l : ℕ}

/-- A predicate is its set of accepted words, with a unique completion in each slot. -/
def ueRule (S : Finset (Fin k → Fin q)) := ∀ j x, ∃! a, Function.update x j a ∈ S
abbrev Tests (q k : ℕ) := {S : Finset (Fin k → Fin q) // ueRule S}

abbrev Edges (n k : ℕ) := {e : Finset (Fin n) // e.card = k}
abbrev Graphs (n m k : ℕ) := {G : Finset (Edges n k) // G.card = m}

def listOf {V : Type} {r : ℕ} (S : {S : Finset V // S.card = r}) : Fin r → V :=
  fun i => (Fintype.equivOfCardEq (α := Fin r) (β := S.val)
    (by rw [Fintype.card_coe,S.2,Fintype.card_fin]) i).1

def assignments (G : Graphs n m k) (s : Fin m → Tests q k) :=
  univ.filter (fun z : Fin n → Fin q =>
    ∀ i, z ∘ listOf (listOf G i) ∈ (s i).val)

/-- Uniform simple graph, then independent uniform uniquely extendable predicates. -/
def simple (n m k q : ℕ) (H : Finset (Fin n → Fin q) → Prop) :=
  (∑ G : Graphs n m k, (∑ s : Fin m → Tests q k,
    if H (assignments G s) then (1:ℝ) else 0) / Fintype.card (Fin m → Tests q k)) /
    Fintype.card (Graphs n m k)

theorem connamacher_molloy (hq : 2 ≤ q) (hk : 3 ≤ k)
    {z : ℝ} (hz : 0 < z) (he : z*(exp z-1)/(exp z-1-z) = k)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Nonempty (Tests q k) ∧
    (∀ a : ℝ, 0 ≤ a → a < g k z → ∀ l : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ a*n →
      m ≤ n.choose k ∧ simple n m k q (fun D => ¬(D.Nonempty ∧
        |(D.card:ℝ)*(q:ℝ)^m/(q:ℝ)^n - 1| ≤ ε ∧ averageTV D l ≤ ε)) ≤ δ) ∧
    (∀ a > g k z, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a*n ≤ (m:ℝ) → m ≤ n.choose k →
      simple n m k q Finset.Nonempty ≤ δ) := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨catalogue_ne,?_,?_⟩
  · intro a h0 ha l
    have h := simple_low q hk hz he h0 ha l hε hδ
    have e (i j) : lowerEvent (A := Fin q) i j l ε = fun D => ¬(D.Nonempty ∧
        |(D.card:ℝ)*(q:ℝ)^j/(q:ℝ)^i - 1| ≤ ε ∧ averageTV D l ≤ ε) := by
      funext D
      simp only [lowerEvent,Fintype.card_fin,averageTV,flatness]
    simpa only [read_simple,e] using h
  · intro a ha
    simpa only [read_simple] using simple_high hq hk hz he ha hδ
```

</details>

## Glossary

| Lean name | Paper notation and meaning |
| --- | --- |
| [`UE.hall`](lean/UE/Bundle.lean#L81) | $F_b(x)$ in (2), maximum excess over sets of variables |
| [`UE.topSet`](lean/UE/Hall.lean#L21) | $S_*$, the largest maximizing set |
| [`UE.volume`](lean/UE/Sampling.lean#L70) | $f_m(j)$ in Appendix A, the expected excess at capacity one with $j$ additional uniform unary rows |
| [`UE.roof`](lean/UE/Roof.lean#L20) | $R_m(j)$, the maximum of $pj+(m-cn)p^k$ over $0\le p\le1$ |
| [`UE.Market`](lean/UE/Market.lean#L21) | Allocation parameters $b,\gamma,T$ and their constraints |
| [`UE.Market.bid` and `votes`](lean/UE/Market.lean#L49) | Current price $y_i^t$ and incoming vote count $v_i^t$ |
| [`UE.Market.bill`](lean/UE/Market.lean#L62) | Total overload $W=\sum_i(L_i-b)_+$ |

## Verification scope

The formal statements include the two-sided limits in Proposition 5 and
Lemma 7, the direct capacity test in Lemma 8, and the exact factorial
identity (11). The counting estimates retain the full relative entropy
and the cardinality of the selected set in (15). The upper theorem needs
at most one completion per slot. The count and marginal limits below
threshold use unique extension.

The [correspondence table](ue.pdf#page=27) distinguishes direct results, combinations, alternative proofs and written illustrations. Five comments in the original proof sources retain earlier numbers. Read the result in Backbone as Lemma 7, Conjectures as Corollary 4, ExactProfile as Lemma 14, LevelSet as Corollary 15 and ParitySharp as the binary specialization of Proposition 19. The table and links above use the current PDF numbering.

For Proposition 19, the paper uses bounded-depth tree neighborhoods. Lean constructs bounded sets permitting a change of the root label by peeling, estimates the probability of collisions and uses a supporting tangent to control the average fraction of vertices without such sets. Both proofs give uniform bounds for competing sets and the same exact agreement limit. A separate binary parity proof uses character sums. See [the proof correspondence](ue.pdf#page=28) and [the extracted declarations](ue.pdf#page=29).

[Audit.lean](lean/Audit.lean) lists 956 theorem roots. The Lean 4.36.0
kernel, Lean4Lean and Nanoda checked the same export. Lean4Lean checked
34,930 declarations including dependencies. The only axioms in the
export are `propext`, `Classical.choice` and `Quot.sound`.
[VERIFICATION.txt](VERIFICATION.txt) records the source build, the
individual axiom checks, the export digest and the three replay results.

## Reproduction

Run these commands from the archive root. The manifest covers every
supplied file except itself. Linux users can also run `sha256sum -c SHA256SUMS`.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
python3 -B checks/run.py
./build.sh --check
```

Run `./build.sh` without arguments to replace the PDF from source. The build uses a fresh directory, three pdfLaTeX passes and checks the final log.

The reference build used TeX Live 2026, pdfTeX 1.40.29, LaTeX 2026-11-01,
`amsart` 2.20.6 and Latin Modern. Matching the TeX distribution and fonts
matters for byte identity. The bibliography is part of the source.

**Lean build and axiom audit.** Install Elan and Git. The first run needs
network access to fetch the pinned dependencies. The release includes the
project sources and dependency manifest, without local caches or binaries.

```sh
./lean/verify.sh --cache
```

Omit `--cache` when the pinned Mathlib dependencies are already built.
Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) are pinned by
[lean-toolchain](lean/lean-toolchain) and [lake-manifest.json](lean/lake-manifest.json).

**Full export and replay.** For this optional step, provide Python 3 and
compatible builds of `leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin`
in the `bin` directory of the pinned Lean toolchain. The checkers must
support Lean export format 3.1.0. The script checks that each root has a
proof term, checks the exported axioms, runs the three checkers and removes
the temporary export.

```sh
./lean/verify.sh --replay
```

The following SHA-256 values identify the four replay executables used on Apple Silicon. Rebuilds for other platforms will have different binary hashes. The shared proof export digest is recorded in Appendix C.

```text
f636fac376b5e32381aa32aa90e4a51e4092176b2a9ad28bc7d7c74d61237897  leanexport
30ef5b70a29002c8835d6a44979876daad8c75380b7a95c05720750f403a0092  leanchecker
5d9522abac7f701e7b5324c96b0be5b0091d5d557b558d2a023d950688eccdea  lean4lean
85daddc584afe0d8fa28e18d4c566219bc3c8ddd8b0d43b90285a8f5b35faf2c  nanoda_bin
```

**Supplementary checks.** Run `python3 -B checks/run.py` from the archive root. The scripts use the Python standard library. The recorded finite outputs were reproduced with Python 3.15.2.

- [Exhaustive enumeration](checks/exhaust.py) covers the two clauses of [Appendix B](ue.pdf#page=26) and larger parity cases. [Survey](checks/survey.py) counts solutions for a fair mixture of S₃ and C₆ equations and compares its solver with exhaustive enumeration on 75 small instances.
- [Finite lemmas](checks/finite_lemmas.py) checks 82,956 table and permutation pairs, matching probabilities, overload bounds, 295,230 insertions, 17,496 peeling steps, and the difference between recorded and terminal prices. It also checks local changes of symbols on 4,870 tables. These finite checks illustrate the proofs and cannot test an asymptotic threshold.
- [Statement checks](checks/statements.py) verifies 14 indexed theorem headers and 15 definitions, including the sampling laws, the distance to uniformity and `Fibre.Result` in [the generated source](tex/signatures.tex), source links and replay metadata. Regenerate after source changes with `python3 -B checks/statements.py --write`.

## Citation and rights

Amund S. Erichsen, *The satisfiability threshold for random uniquely extendable constraints*, preprint, version 1.0.0, December 2026.
[doi:10.5281/zenodo.25396701](https://doi.org/10.5281/zenodo.25396701) · [GitHub release](https://github.com/aserich/math/releases/tag/ue-v1.0.0)

Copyright © 2026 Amund S. Erichsen. All rights reserved in the manuscript and LaTeX sources.
The [MIT license](LICENSE-MIT.txt) applies only to the author's Lean source files,
Python scripts and shell scripts. Third-party dependencies retain their own licenses.
