# The ordinary assignment LP attains the matching threshold under weak Gaussian correlations

Amund S. Erichsen · [amund.s.erichsen@proton.me](mailto:amund.s.erichsen@proton.me)

[Paper](ordinary.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25421807) · [BibTeX](citation.bib) · [LaTeX](tex/ordinary.tex) · [Supplement](supplement/ordinary-supplement.pdf) · [Proof index](lean/INDEX.tsv) · [Verification log](VERIFICATION.txt)

For a fixed number of weakly correlated Gaussian views with known
covariance, the ordinary LP recovers all matches with high probability
when the mutual information across every cut is at least
$(2+\varepsilon)\log n$ for fixed $\varepsilon>0$. Comparing plans
directly closes the gap left by the half-edge dual certificate.
Swapping two objects across a minimum-energy cut gives the sharp
asymptotic margin even among fractional competitors.

## Reading the paper

1. [Theorems 1 and 2](ordinary.pdf#page=2) give exact recovery and the
   sharp margin. The number of views is fixed and dimensions may differ.
2. [The local test](ordinary.pdf#page=4) and [Proposition 3](ordinary.pdf#page=5)
   give a deterministic loss per unit of displaced mass for arbitrary
   pair scores. [Lemma 4](ordinary.pdf#page=6) transfers bounded-set
   estimates to all plans. [Section 4](ordinary.pdf#page=8) completes
   the proof of the proposition.
3. [Lemma 5](ordinary.pdf#page=9) verifies the tests for Gaussian data.
   [Section 6.1](ordinary.pdf#page=10) proves the sharp margin and
   [Section 6.2](ordinary.pdf#page=12) deduces the full
   $(\varepsilon/2)\log n$ tolerance and the rounding guarantee.
4. [Proposition 7 and open questions](ordinary.pdf#page=13) close the
   main text. The triangular prism has LP value 9 and integer optimum 8.
   [Supplement S2](supplement/ordinary-supplement.pdf#page=3) treats
   the added partition constraints on three and four views.
   [Supplement S4](supplement/ordinary-supplement.pdf#page=6) gives
   the clipping rule, rounding grid and bit counts for Appendix A.

## How to read the formal results

Start with [the displayed LP](lean/RowLP/Statement.lean#L19) for common
width. Then read [the retained-coordinate objective](lean/OrdinaryWidth.lean#L19)
and the [unequal-width results](lean/OrdinaryLimits.lean#L24).
[Appendix C](ordinary.pdf#page=14) summarizes coverage. The table below uses
the numbering of the paper and supplement in this directory. The [full
index](lean/INDEX.tsv) reports all 433 audited theorem names and inclusive
source line ranges relative to `lean/`.

| Paper or supplement | Lean declaration or scope |
| --- | --- |
| Theorem 1, common width and strict recovery | [`RowLP.Statement.recovery`](lean/RowLP/Statement.lean#L50), [`RowLP.robust_recovery`](lean/RowLP/Result.lean#L73) |
| Theorem 1, uniform perturbations at common width | [`RowLP.Stability.quantitative`](lean/Robustness/Tolerance.lean#L20), [`RowLP.Stability.half_tolerance`](lean/Robustness/Tolerance.lean#L57), [`RowLP.Stability.perturbation_iff`](lean/Robustness/Perturb.lean#L71) |
| Theorem 1, different widths | [`RowLP.Width.recovery`](lean/OrdinaryLimits.lean#L24), [`RowLP.Width.all_perturbations`](lean/OrdinaryLimits.lean#L48), [`RowLP.Width.perturbations`](lean/Robustness/WidthRounding.lean#L42), [`RowLP.Width.view_growth`](lean/Robustness/ViewSize.lean#L70) |
| Theorem 2, sharp margin | [`RowLP.Stability.sharp`](lean/Robustness/Statement.lean#L24), [`RowLP.Stability.asymptotic`](lean/Robustness/Radius.lean#L93), [`RowLP.Width.sharp_margin`](lean/OrdinaryLimits.lean#L68). The energy comparison is uniform over cuts. |
| §6.2, margin in information units | [`RowLP.Width.sandwich`](lean/Robustness/CutRatio.lean#L52), [`RowLP.Width.compare_minima`](lean/Robustness/CutRatio.lean#L66), [`RowLP.Width.min_ratio`](lean/Robustness/CutRatio.lean#L106), [`RowLP.Width.energy_margin`](lean/Robustness/InformationMargin.lean#L31), [`RowLP.Width.information_margin`](lean/Robustness/InformationMargin.lean#L66). For every finite $c>2$, the limit is $c-\sqrt{2c}$, simultaneously over row orders. |
| Equality of scores, energies and weak-correlation bounds | [`RowLP.Width.objective_eq`](lean/OrdinaryWidth.lean#L43), [`RowLP.Width.energy_eq`](lean/OrdinaryWidth.lean#L26), [`RowLP.Width.padded_weak`](lean/OrdinaryLimits.lean#L18) |
| Gaussian sample and single-object laws | [`RowLP.Width.image_law`](lean/OrdinaryGaussian.lean#L10), [`RowLP.Width.sample_law`](lean/OrdinaryGaussian.lean#L37), [`RowLP.Width.object_law`](lean/OrdinaryGaussian.lean#L51) |
| Radius and swaps | [`RowLP.Stability.margin_control`](lean/Robustness/Radius.lean#L58), [`RowLP.Stability.margin_exceeded`](lean/Robustness/Radius.lean#L76), [`RowLP.Stability.ArrayTests.extreme`](lean/Robustness/Extreme.lean#L51) |
| Whitening and cut information, (1) and (27) | [`RowLP.Raw.pair_score`](lean/RowLP/Whitening.lean#L42), [`RowLP.Raw.normalized_cut`](lean/RowLP/CutInvariant.lean#L63), [`MultiView.Many.cut_signal`](lean/MultiView/ManyCuts.lean#L110) |
| Separated pairs, (8)–(10) | [`RowLP.crossing_ge`](lean/RowLP/Cuts.lean#L47), [`RowLP.Rows.loss_ge`](lean/RowLP/Cuts.lean#L98), [`RowLP.Rows.contrast`](lean/RowLP/Contrast.lean#L57) |
| Lemma 4, transfer | [`Transfer.singleton_finish`](lean/Transfer/LastRound.lean#L12), [`Transfer.Demands.local_transfer`](lean/Transfer/LastRound.lean#L35). The singleton comparison closes the last round with tests of size $K^r$. |
| Endpoint incidence, (17) | [`RowLP.endpoint`](lean/RowLP/Incidence.lean#L48), [`RowLP.balanced`](lean/RowLP/Incidence.lean#L75) |
| Supporting lines, (18)–(21) | [`RowLP.lower_loss`](lean/RowLP/Scores.lean#L56), [`RowLP.upper_gain`](lean/RowLP/Scores.lean#L36) |
| Proposition 3, deterministic loss (7) and cancellation (22) | [`RowLP.Stability.local_loss`](lean/Robustness/LocalTests.lean#L22), [`RowLP.Stability.pair_size`](lean/Robustness/LocalTests.lean#L11), [`RowLP.Stability.deterministic`](lean/Robustness/ApplyLevel.lean#L94), [`RowLP.Stability.three_views`](lean/Robustness/ApplyLevel.lean#L106). The hypotheses of (4)–(6) give the constant $39/1024$. |
| Lemma 5, scaled Gaussian tests (23)–(26) | [`MultiView.Many.fixed_moments`](lean/MultiView/ManyLimit.lean#L36), [`RowLP.Stability.shrink_moments`](lean/Robustness/Scale.lean#L28), [`RowLP.grid_tail`](lean/RowLP/Tails.lean#L70), [`RowLP.grid_limit`](lean/RowLP/Tails.lean#L104). The unscaled application is [`RowLP.gaussian`](lean/RowLP/Gaussian.lean#L43). |
| Corollary 6, approximate optimization | [`RowLP.Width.rounding`](lean/Robustness/WidthRounding.lean#L17), [`RowLP.Stability.exact_of_secure`](lean/Robustness/Rounding.lean#L38), [`RowLP.approximate_recovery`](lean/RowLP/Approximate.lean#L82). Every coefficient $0<c<2+\varepsilon-\sqrt{4+2\varepsilon}$ is allowed. |
| Appendix A and Supplement S4, integer scores | [`RowLP.Raw.recovery`](lean/RowLP/Heterogeneous.lean#L89), [`RowLP.Finite.integer_eq`](lean/RowLP/Finite.lean#L25), [`RowLP.Finite.record_bounds`](lean/RowLP/Finite.lean#L78), [`RowLP.Finite.three_tenths`](lean/Robustness/Encoding.lean#L95), [`RowLP.Finite.integer_recovery`](lean/RowLP/Integer.lean#L18) |
| Supplement S4, signed bit counts | [`RowLP.Finite.number_pairs`](lean/Robustness/Encoding.lean#L112), [`RowLP.Finite.poly_bound`](lean/Robustness/Encoding.lean#L41), [`RowLP.Finite.bits_log`](lean/Robustness/Encoding.lean#L25), [`RowLP.Finite.signed_bits`](lean/Robustness/Encoding.lean#L71). All records satisfy the size bound, including clipped observations. |
| Program dimensions | [`RowLP.Program.columns`](lean/RowLP/Program.lean#L20), [`RowLP.Program.column_nonzeros`](lean/RowLP/Program.lean#L34) |
| Signed equal correlations | [`RowLP.Common.exact_norm`](lean/RowLP/Exchangeable.lean#L140), [`RowLP.Common.signed_cut`](lean/Robustness/Signed.lean#L17), [`RowLP.Common.minimum`](lean/Robustness/Signed.lean#L26), [`RowLP.Common.signed_recovery`](lean/Robustness/Signed.lean#L58), [`RowLP.Common.precision_eq`](lean/Robustness/Precision.lean#L19), [`RowLP.Common.likelihood`](lean/Robustness/Precision.lean#L120) |
| Three views and the half-edge comparison | [`RowLP.Common.example_info`](lean/Robustness/ThreeView.lean#L64), [`RowLP.Common.example_radius`](lean/Robustness/ThreeView.lean#L83). [`RowLP.Width.beyond_prices`](lean/Robustness/HalfEdge.lean#L43) uses Wang and Hu’s Proposition 22(b) as its prices hypothesis. |
| Proposition 7 and Supplement S2, three-view prism | [`RowLP.Prism.values`](lean/Robustness/StrictGap.lean#L20), [`RowLP.Prism.fractional_optimum`](lean/Robustness/StrictGap.lean#L30), [`RowLP.Prism.fractional_entry`](lean/Robustness/PrismUnique.lean#L92), [`RowLP.Prism.spectrum_covariance`](lean/Robustness/StrictGap.lean#L15), [`RowLP.Prism.gaussian_gap`](lean/Robustness/StrictGap.lean#L36) |
| Minimality of the prism | [`RowLP.Small.single`](lean/Robustness/Minimal.lean#L11), [`RowLP.Small.two_views`](lean/Robustness/Minimal.lean#L59), [`RowLP.Stability.binary_optimal`](lean/Robustness/Complement.lean#L47) |
| Continuity and Gaussian support | [`RowLP.Optimum.lipschitz`](lean/Robustness/Optimum.lean#L63), [`RowLP.Optimum.cont`](lean/Robustness/Optimum.lean#L80), [`RowLP.Common.open_event`](lean/Robustness/OpenLaw.lean#L26), [`RowLP.Optimum.positive_gap`](lean/Robustness/Optimum.lean#L89) |
| [Supplement S1](supplement/ordinary-supplement.pdf#page=1), pair refinement | [`Transfer.Short.transfer`](lean/Robustness/Level.lean#L51), [`Transfer.Short.formula`](lean/Robustness/Level.lean#L20), [`Transfer.Short.thirty_one`](lean/Robustness/Level.lean#L65) |
| Supplement S2, four views | [`RowLP.Separation.values`](lean/Robustness/StrictGap.lean#L58), [`RowLP.Separation.unique`](lean/Robustness/Octahedron.lean#L80), [`RowLP.Separation.spectrum_covariance`](lean/Robustness/StrictGap.lean#L53), [`RowLP.Separation.gaussian_gap`](lean/Robustness/StrictGap.lean#L74) |
| Supplement S2, finite counts | [`RowLP.Separation.triangles_table`](lean/Robustness/MatchCounts.lean#L42), [`RowLP.Separation.normalized_orders`](lean/Robustness/MatchCounts.lean#L58), [`RowLP.Separation.matching_value`](lean/Robustness/MatchCounts.lean#L70), [`RowLP.Separation.count_maxima`](lean/Robustness/MatchCounts.lean#L48). Exactly 15 of the 216 matchings attain 16. |
| External results | The converse is [Wang and Hu, Theorem 3(b)](https://arxiv.org/pdf/2611.32892v1). The polynomial-time conclusion invokes Khachiyan’s rational LP theorem. |
| Appendix B and [Supplement S3](supplement/ordinary-supplement.pdf#page=4) | Computational checks of stored scores. [Regenerate the figure data](supplement/figure.py) or inspect the [optimization certificates](benchmark/solver.py). |

Lemma 4 applies to arbitrary demands with the endpoint condition.
For pairs, Supplement S1 also gives the smaller test sizes
$M_0=1$, $M_{j+1}=2M_j+K-2$. The inequality $M_r\le K^r$ is proved in
[`RowLP.Stability.pair_size`](lean/Robustness/LocalTests.lean#L11).
[Section 6.1](ordinary.pdf#page=10) uses the sign of the loss on
the scaled table. The corresponding lower bound is
[`RowLP.Stability.leading`](lean/Robustness/ScaleLimit.lean#L88).

### Model and quantifiers

* `V` is the fixed ordered set of views. For size `n` the object indices
  are `Fin n`. The reference view `r` only identifies the common object of
  a planted tuple. Every permutation sends a displayed position to its
  original object. The failure event quantifies existentially over row
  orders, so outside it the same sample succeeds for every order.
* [`logCut`](lean/MultiView/Schur.lean#L124) uses one half of the natural log
  of the determinant ratio. [`Small`](lean/MultiView/Precision.lean#L74) bounds
  the absolute quadratic form of the normalized covariance minus the identity.
  For symmetric matrices this is the operator norm bound. The hypotheses
  `pop` and `weak` require eventual positive definiteness and convergence of
  this norm to zero. The [whitening matrix](lean/RowLP/Whitening.lean#L56)
  acts separately on the views.
* In `RowLP.Statement`, `D n` indexes one view. In `RowLP.Width` it
  indexes all retained coordinates, and `o n` maps each coordinate to
  its view. [Padding](lean/MultiView/Padding.lean#L42) adds independent
  standard normal coordinates. [Extraction and shuffling](lean/MultiView/Padding.lean#L144)
  keep the observed coordinates. [`synth`](lean/MultiView/ManyPopulation.lean#L27)
  applies a covariance square root independently to each object. The
  joint law in `sample_law` has covariance `I_n ⊗ C`.
* [`Secure`](lean/Robustness/Relabel.lean#L20) and [`Bracket`](lean/Robustness/Relabel.lean#L24) express a
  strict lower bound on every competing ratio and a two-object swap
  with distance four below the upper bound. [`margin`](lean/Robustness/Radius.lean#L23)
  is the infimum of those ratios. In `sharp_margin` the cut sequence is
  chosen before the random draws and may vary with the covariance.
  [`Exact`](lean/Robustness/Rounding.lean#L34) tests the entries of an
  approximately optimal feasible array against one half.

<details>
<summary>Exact Lean declarations for the LP, recovery and sharp margin</summary>

The excerpts include the source files’ local variable binders so the
hypotheses of each theorem are visible. Names omitted between excerpts
are defined in the linked modules.

[RowLP/Statement.lean](lean/RowLP/Statement.lean)

```lean
namespace RowLP.Statement
open MultiView.Many MultiView.Information Matrix Finset Filter Topology
open ProbabilityTheory MeasureTheory
noncomputable section

variable {V I D : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D]

/-- The entire feasible set. -/
def admissible (z : (V → I) → ℝ) : Prop :=
  (∀ e, 0 ≤ z e) ∧ ∀ a i, (∑ e, if e a = i then z e else 0) = 1

/-- Each permutation sends a displayed row to its original object. -/
def planted (r : V) (σ : V → Equiv.Perm I) (e : V → I) : ℝ :=
  if ∀ a, σ a (e a) = σ r (e r) then 1 else 0

/-- Original coordinates with inverse marginal covariances.
Only C and the displayed observations are used to score a candidate. -/
def score (C : Matrix (V × D) (V × D) ℝ) (Y : (V × I) × D → ℝ) (e : V → I) :=
  ∑ p : {p : V × V // p.1 < p.2},
    let a := p.val.1
    let b := p.val.2
    let S := fun a b => C.submatrix (Prod.mk a) (Prod.mk b)
    let y := fun a d => Y ((a,e a),d)
    y a ⬝ᵥ (((S a a)⁻¹ * S a b * (S b b)⁻¹) *ᵥ y b)

```

```lean
theorem recovery {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (C : ∀ n, Matrix (V × D n) (V × D n) ℝ)
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (Raw.normalized (C n)) h)
    {ε : ℝ} (he : 0 < ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*Real.log n ≤ logCut (C n) (fun j => j.1 ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          ¬(admissible (planted r σ) ∧ ∀ z, admissible z → z ≠ planted r σ →
            (∑ e, z e * score (C n) Y e) < ∑ e, planted r σ e * score (C n) Y e)})
      atTop (𝓝 0) := by
  have ht := Raw.ordinary_lp r C pop weak he info
  simp_rw [literal] at ht
  exact ht
end
end RowLP.Statement
```

[OrdinaryLimits.lean](lean/OrdinaryLimits.lean)

```lean
open MultiView.Many MultiView.Many.Padding MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open RowLP.Stability hiding extract pad
noncomputable section
namespace RowLP.Width
variable {V : Type*} [Fintype V] [LinearOrder V]
    {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (r : V) (o : ∀ n, D n → V) (C : ∀ n, Matrix (D n) (D n) ℝ)
    (pop : ∀ᶠ n in atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (Raw.compact (o n) (C n)) h)

include pop weak
theorem all_perturbations {ε : ℝ} (he : 0 < ε)
    (info : ∀ᶠ n : ℕ in atTop, ∀ B : Finset V, B.Nonempty → B ≠ univ →
      (2+ε)*log n ≤ logCut (C n) (fun j => o n j ∈ B)) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Z := extract (o n) (synth (Fin n) (pad (o n) (C n)) *ᵥ x.ofLp)
          let w := objective (o n) (C n) (shuffle (o n) σ Z)
          let p := Statement.planted r σ
          ¬(Statement.admissible p ∧ ∀ w', (∀ e, |w' e - w e| ≤ ε/2 * log n) →
             ∀ z, Statement.admissible z → z ≠ p → value w' z < value w' p)})
          atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (recovery r o C pop weak he info)
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hg := mul_nonneg (by positivity : 0 ≤ ε/2) (log_pos (show (1:ℝ) < n by exact_mod_cast hn)).le
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩
  exact ⟨σ,fun h => bad ⟨h.1.1,(perturbation_iff r σ _ hg).mp h.1⟩⟩

theorem sharp_margin {B : ℕ → Finset V} {a : ℕ → ℝ}
    (cut : ∀ᶠ n in atTop, (B n).Nonempty ∧ B n ≠ univ ∧
      boundary (weightSq (o n) (C n)) (B n) = a n ∧
      ∀ U : Finset V, U.Nonempty → U ≠ univ → a n ≤ boundary (weightSq (o n) (C n)) U)
    {ε : ℝ} (he : 0 < ε) (sep : ∀ᶠ n : ℕ in atTop, (4+ε)*log n ≤ a n)
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Z := extract (o n) (synth (Fin n) (pad (o n) (C n)) *ᵥ x.ofLp)
          let w := objective (o n) (C n) (shuffle (o n) σ Z)
          let p := Statement.planted r σ
          ¬(Bracket r σ w (B n) (a n/2-(1+z)*√(a n*log n)) (a n/2-(1-z)*√(a n*log n)) ∧
            (ratios p w).Nonempty ∧ BddBelow (ratios p w) ∧
            |Stability.margin p w - (a n/2-√(a n*log n))| ≤ z*√(a n*log n))})
          atTop (𝓝 0) := by
  let P := fun n => pad (o n) (C n)
  have hm : ∀ᶠ n in atTop, Minimum (P n) (B n) (a n) := by
    filter_upwards [pop,cut] with n hn ht
    unfold Minimum P
    rw [energy_eq _ _ hn]
    exact ht
  have ht := sharp r P (pop.mono fun _ h => Raw.pad_positive _ h)
    (padded_weak o C pop weak) hm he sep hz
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [pop] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩
  refine ⟨σ,fun h => ?_⟩
  dsimp only [P] at h
  rw [objective_eq _ _ hn] at h
  apply bad
  exact ⟨h,(limits h).1,(limits h).2.1,by
    apply accuracy (B:=B n)
    convert h using 1 <;> first | rfl | ring⟩
end RowLP.Width
```

</details>

## Verification

Lean 4.36.0, Lean4Lean and Nanoda checked one export. Lean4Lean
checked 59,898 declarations including dependencies. The index gives the line range of each theorem.

| Namespace | Theorem roots |
| --- | ---: |
| RowLP.Width | 28 |
| RowLP.Common | 38 |
| RowLP.Stability | 121 |
| Other RowLP | 142 |
| Transfer | 93 |
| MultiView | 11 |
| **Total** | **433** |

[Audit.lean](lean/Audit.lean) lists the 433 roots. A root is a named
theorem whose proof and transitive dependencies enter the export.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
The audit checks each root and the export check confirms each theorem
record contains a proof term. [VERIFICATION.txt](VERIFICATION.txt)
records the build, axiom dependencies, export digest and replay results.

## Reproduction

Run these commands from the archive root. The manifest covers every supplied
file except itself. Linux users can also run `sha256sum -c SHA256SUMS`.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
build=$(mktemp -d)
for pass in 1 2 3
do
  (cd tex && pdflatex -halt-on-error -interaction=nonstopmode \
    -output-directory="$build" ordinary.tex)
  (cd supplement && pdflatex -halt-on-error -interaction=nonstopmode \
    -output-directory="$build" ordinary-supplement.tex)
done
cmp ordinary.pdf "$build/ordinary.pdf"
cmp supplement/ordinary-supplement.pdf "$build/ordinary-supplement.pdf"
```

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

**Numerical data and finite examples.** The following commands need only
Python 3.10 or later. They read the saved outcomes and verify the four-view
enumeration and the three standalone rational witnesses.

```sh
python3 -B supplement/figure.py
python3 -B supplement/verify_separation.py
(cd benchmark && shasum -a 256 -c SHA256SUMS && python3 -B verify_examples.py)
```

[Figure 1](ordinary.pdf#page=14) uses nine primary settings with 2,000
trials each. The half-edge prices certified 7,052 recoveries. The ordinary
LP recovered 9,753 more when these prices failed. In ten cases the LP
optimum was fractional. Integer optimization on those cases changed the
recovery indicator once. Certification applies to the recorded binary64
pair scores. The draws are illustrative and do not estimate the asymptotic
threshold.

A full rerun with the reference Python 3.12.16 environment reproduced
all non-timing columns in all 36,000 trials. The aggregate totals, the
integer search table and the validation report matched byte for byte.
All 132 LP cross-checks passed. These checks use a separate
formulation and solver algorithm within the same HiGHS library.

The [benchmark directory](benchmark/) preserves the original 33 trial
files, scripts and dated study notes. Those notes predate the theorem.
Their original transformed-score comparison and controls are retained
for reproducibility. The paper reports only the ordinary LP, half-edge
prices and integer diagnostic. See [Supplement S3](supplement/ordinary-supplement.pdf#page=4)
and [reproduction instructions](benchmark/REPRODUCE.md) for additional
checks and the full simulation. To repeat the run in a separate directory
using Python 3.12 with the [pinned packages](benchmark/requirements.txt),
use a new environment and an unused output path.

```sh
set -eu
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
"$work/venv/bin/python" -m pip install -r benchmark/requirements.txt
PYTHON="$work/venv/bin/python" sh benchmark/reproduce.sh "$work/replay"
"$work/venv/bin/python" -B supplement/figure.py "$work/replay"
```

## Citation and rights

Amund S. Erichsen, *The ordinary assignment LP attains the matching threshold under weak Gaussian correlations*, preprint, version 1.0.0, December 2026.
[doi:10.5281/zenodo.25421807](https://doi.org/10.5281/zenodo.25421807) · [GitHub release](https://github.com/aserich/math/releases/tag/ordinary-v1.0.0)

Copyright © 2026 Amund S. Erichsen. All rights reserved in the manuscript and LaTeX sources.
The [MIT license](LICENSE-MIT.txt) applies only to the author's Lean source files,
Python scripts and shell scripts. Third-party dependencies retain their own licenses.
