# The replica formula for irregular LDPC codes on symmetric channels

Amund S. Erichsen · [amund.s.erichsen@proton.me](mailto:amund.s.erichsen@proton.me)

[Paper](ldpc.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25395019) · [BibTeX](citation.bib) · [LaTeX](tex/ldpc.tex) · [Proof index](lean/INDEX.tsv) · [Verification log](VERIFICATION.txt) · [Checksums](SHA256SUMS)

**Version 1.1.0.** The new proof strategy separates the comparison on the graph from the argument that a maximizer satisfies density evolution. A running (3,5) example, a diagram of the matching and a plot of the erasure objective accompany expanded proofs. The scalar recursion now states the all-unary exception explicitly. The twelve numbered statements, Lean sources and replay record are unchanged from [version 1.0.0](https://doi.org/10.5281/zenodo.25387521).

**Theorem 1** gives the limiting graph-averaged conditional entropy per bit for bounded-degree irregular binary parity-check codes at every noise level, including the MAP threshold. With one uniform matching and memoryless symmetric channels, the maximum over all bias laws agrees with the maximum over density-evolution fixed points. Section 8 gives the erasure formula and a regular example of odd check degree.

**Corollary 9** identifies the uncoupled MAP entropy threshold with the onset of positive maximum Bethe entropy along a common degraded BMS family on a bounded-below index set. For positive design rate, minimum degrees at least two and a family indexed by channel entropy, it also identifies the [energy-gap threshold of Kumar, Young, Macris and Pfister](https://arxiv.org/pdf/1309.7543v2#page=8).

**Corollary 10** gives the density-evolution BP threshold as length and then width tend to infinity. The strict case uses [Kumar et al., Theorem 44](https://arxiv.org/pdf/1309.7543v2#page=12) and [Theorem 47](https://arxiv.org/pdf/1309.7543v2#page=13). The extension when the gap and stability thresholds coincide uses their coupled potential and the negative trial in §8.2. The extension and the inner limit at fixed width are written proofs only.

The proof of the replica formula is self-contained. Lemma 3 is the supporting inequality. Lemma 5 evaluates the size increment, and Proposition 6 bounds it pointwise. Proposition 7 explains why a symmetric maximizer is fixed whenever some check has degree at least two. If the only nontrivial checks are unary, the objective is constant and the constant update still selects a fixed maximizer.

**Verification scope.** Two proofs give the uniform-matching limit. The [direct proof](lean/OnePool/Direct.lean) uses the one-pool sweep, sums the insertion estimates and constructs a symmetric maximizing fixed point. The [selection proof](lean/GeneralBMS.lean) starts from the general prescribed-degree result. The export also covers simple matchings, growing block lengths with converging degree proportions and the energy-gap identity. Lean pins whole copies in the insertion argument. The paper pins individual bits. For coupled BP the convergence and monotonicity of the actual window update are proved. The two cited results on saturation and the converse enter as hypotheses. This package builds independently of the companion paper.

[Replica formula (p. 1)](ldpc.pdf#page=1) · [Proof strategy (p. 4)](ldpc.pdf#page=4) · [Pinning (p. 7)](ldpc.pdf#page=7) · [Supporting inequality (p. 8)](ldpc.pdf#page=8) · [Insertion (p. 9)](ldpc.pdf#page=9) · [Fixed maximizer (p. 12)](ldpc.pdf#page=12) · [Growing lists (p. 14)](ldpc.pdf#page=14) · [Thresholds (p. 16)](ldpc.pdf#page=16) · [Stability boundary (p. 16)](ldpc.pdf#page=16) · [Coupled decoding (p. 18)](ldpc.pdf#page=18) · [Erasure formula (p. 19)](ldpc.pdf#page=19) · [Odd checks (p. 22)](ldpc.pdf#page=22) · [Formal verification (p. 24)](ldpc.pdf#page=24)

[Statement guide](#statement-guide) · [Traceability](#traceability) · [Verification record](#verification-record) · [Reproduction](#reproduction)

## Statement guide

| Manuscript | Lean |
| --- | --- |
| Degree lists | `v` and `w` assign the `k` half-edges on each side to the `d` bits and `m` checks. The matching is a permutation of all `n*k` positions. |
| Uniform binary codeword | [`solutions` and `feasible`](lean/OnePool/Ensemble.lean#L19) describe the zero syndrome and its nonempty fibre. [`codeEntropy`](lean/OnePool/Kernel.lean#L18) averages the uniform-code conditional entropy per variable. [`functional`](lean/OnePool/Charge.lean#L40) is the site sum plus the parity correction. Dividing by `Real.log 2` converts nats to bits. |
| Bias, symmetry and Gaussian observations | A [`Belief`](lean/OnePool/Bits.lean#L13) is a law on binary probability vectors. Subtracting the two entries gives the bias. [`Sym`](lean/Symmetry.lean#L12) exchanges the two bit laws by a measurable isomorphism. The parameter `v` of [`awgn`](lean/Symmetry.lean#L44) is the variance. |
| The potential | [Incoming messages and site term](lean/OnePool/Site.lean#L34), [check correction](lean/OnePool/BinaryEntropy.lean#L42) and [score in bits](lean/OnePool/Site.lean#L61). The Gaussian definition uses mean `a` for `true`, so the sign convention in §2 corresponds to amplitude `-a`. |
| Erasures and simplicity | [Scalar function](lean/Erasure/Potential.lean#L17), [simple-graph entropy](lean/SimpleCoding.lean#L15). The archive also records separate results for a particular regular ensemble. |

<details>
<summary>Four of the statements from Appendix A.2, with the main definitions</summary>

These are excerpts of the linked sources, with theorem proofs omitted. The commands below run the full modules.

**[OnePool · Matching, solutions and entropy](lean/OnePool/Ensemble.lean)**

```lean
abbrev Matching (n k : ℕ) := Equiv.Perm (Fin n × Fin k)

/-- All n*k sockets are permuted together. A check is satisfied when
    an even number of ones reaches it, counting repeated incidences. -/
def solutions (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) :
    Finset (Words n d) := by
  classical
  exact univ.filter fun x => ∀ i r,
    (∏ j ∈ atCheck w r, bit (x (σ (i,j)).1 (v (σ (i,j)).2))) = 1

theorem feasible (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) :
    (solutions v w σ).Nonempty

def entropyBits (v : Fin k → Fin d) (w : Fin k → Fin m)
    (U : Fin d → Bool → Selection.Dist A) (n : ℕ) :=
  (Selection.Dist.uniform (Matching n k)).E
    (fun σ => conditionalEntropy (lottery (feasible v w σ)) (reports U)) / n / d / log 2
```

**[OnePool · Symmetry under bit complement](lean/OnePool/Reindex.lean)**

```lean
def flip : Equiv.Perm Bool :=
  Function.Involutive.toPerm complement (by intro x; cases x <;> rfl)

/-- Complementary posteriors have the same distribution. -/
def SymmetricLaw (μ : Belief) :=
  ∀ f : Bias → ℝ, Continuous f → av μ (f ∘ permute flip) = av μ f
```

**[Sockets.Profile · Omit the returning edge and update](lean/Sockets/Profile.lean)**

```lean
def without (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) (j : Fin k) :=
  let i := P.home j
  hole (P.prior i) (P.obs i) (keepFor P.home (received P t μ) i) j

def step (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) (i : Fin k) :=
  lawSum (P.prior (P.home i)) (routes P.tag i) (P.without t μ)
```

**[OnePool · Messages and Bethe value](lean/OnePool/Site.lean)**

```lean
def incoming (w : Fin k → Fin m) (x : Belief) : Rate Bool :=
  fun f => (Selection.Dist.uniform (Fin k)).E fun j =>
    batch (av x) k fun p => soft |prediction ((atCheck w (w j)).erase j) p| f

def site (v : Fin k → Fin d) (w : Fin k → Fin m)
    (U : Fin d → Bool → Selection.Dist A) (x : Belief) (i : Fin d) :=
  remaining fair (localTest (U i) ⋆ₛ stack (fun j =>
    if i = v j then incoming w x else skipObs)) / log 2

def scoreBits (v : Fin k → Fin d) (w : Fin k → Fin m)
    (U : Fin d → Bool → Selection.Dist A) (x : Belief) :=
  ((∑ i, site v w U x i) + ∑ r, adjust x (atCheck w r).card) / d
```

**[OnePool.Statement.bms](lean/OnePool/Statement.lean)**

```lean
theorem bms {d m k : ℕ} [NeZero d] [NeZero k]
    {A : Type} [Fintype A] [Nonempty A] (v : Fin k → Fin d) (w : Fin k → Fin m)
    (U : Fin d → Bool → Selection.Dist A)
    (hs : ∀ i, ∃ σ : Equiv.Perm A, ∀ x y, U i (!x) y = U i x (σ y)) :
    (∀ n (σ : Matching n k), (solutions v w σ).Nonempty) ∧
    ∃ μ : ProbabilityMeasure
        ({p : Bool → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}), SymmetricLaw μ ∧
      (ensemble v w U).step 1 (common k μ) = common k μ ∧
      (∀ ν : ProbabilityMeasure
        ({p : Bool → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}),
        scoreBits v w U ν ≤ scoreBits v w U μ) ∧
      Tendsto (entropyBits v w U) atTop (𝓝 (scoreBits v w U μ))
```

**[OnePool · Entropy in nats](lean/OnePool/Kernel.lean)**

```lean
def givenWiring (P : Profile Bool Unit d m k) (e : Design n P.tag) :=
  remaining (lottery (code_nonempty P e)) (stack (observed P.model))

def codeEntropy (P : Profile Bool Unit d m k) (n : ℕ) :=
  (wireLaw n P.tag).E (givenWiring P) / n / d
```

**[OnePool · Functional in nats](lean/OnePool/Charge.lean)**

```lean
def functional (P : Profile Bool Unit d m k) (x : Belief) :=
  ((∑ i, remaining (P.prior i) (P.root 1 (common k x) i)) +
    ∑ r, correction x (atCheck P.check r).card) / d
```

**[Codes.Channel · Symmetry and Gaussian laws](lean/Symmetry.lean)**

```lean
variable {Y : Type} [MeasurableSpace Y]
    (K : Bool → Measure Y) [∀ x, IsProbabilityMeasure (K x)]

def Sym := ∃ T : Y ≃ᵐ Y, ∀ x, (K x).map T = K (!x)

def awgn (a : ℝ) (v : ℝ≥0) (x : Bool) := gaussianReal (if x then a else -a) v
```

**[Codes.Coding · Parity and local channel](lean/Coding.lean)**

```lean
def design (v : Fin k → Fin d) (w : Fin k → Fin m) (L : Fin d → Rate Bool) :
    Profile Bool Unit d m k :=
  ⟨fun _ => fair,L,v,w,fun r => hard (atCheck w r),fun _ => ()⟩

def exactChannel (i : Fin d) := Codes.Channel.full (W i)
```

**[Codes.Coding.bms and Codes.Coding.gaussian](lean/GeneralBMS.lean)**

```lean
variable {Y : Type} [MeasurableSpace Y]
variable {d m k : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
    (W : Fin d → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (W i x)]

variable [NeZero d] [NeZero k]

theorem bms (hs : ∀ i, Sym (W i)) :
    let P := design v w (exactChannel W)
    ∃ x : Belief, SymmetricLaw x ∧ P.step 1 (common k x) = common k x ∧
      (∀ y : Belief, functional P y / Real.log 2 ≤ functional P x / Real.log 2) ∧
      Tendsto (fun n => codeEntropy P n / Real.log 2) atTop (𝓝 (functional P x / Real.log 2))

theorem gaussian (a : Fin d → ℝ) (σ2 : Fin d → NNReal) :
    let P := design v w (exactChannel (fun i => awgn (a i) (σ2 i)))
    ∃ x : Belief, SymmetricLaw x ∧ P.step 1 (common k x) = common k x ∧
      (∀ y : Belief, functional P y / Real.log 2 ≤ functional P x / Real.log 2) ∧
      Tendsto (fun n => codeEntropy P n / Real.log 2) atTop (𝓝 (functional P x / Real.log 2))
```

**[OnePool.Erasure · Scalar function](lean/Erasure/Potential.lean)**

```lean
/-- The expected site erasure probability less one unit for each
    check that would charge at least two erased inputs. -/
def scalar (v : Fin k → Fin d) (w : Fin k → Fin m) (ε : Fin d → ℝ) (x : ℝ) :=
  ((∑ i, atBit v w ε i x) - ∑ r, checkCost (count w r) x)/d
```

**[OnePool.Erasure.Statement.one_pool](lean/Erasure/Statement.lean)**

```lean
theorem one_pool {d m k : ℕ} [NeZero d] [NeZero k]
    (v : Fin k → Fin d) (w : Fin k → Fin m)
    {ε : Fin d → ℝ} (he : ∀ i, ε i ∈ Set.Icc (0:ℝ) 1) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      (∀ y ∈ Set.Icc (0:ℝ) 1, scalar v w ε y ≤ scalar v w ε x) ∧
      Tendsto (entropyBits v w (transmit he)) atTop (𝓝 (scalar v w ε x))
```

</details>

## Traceability

[INDEX.tsv](lean/INDEX.tsv) gives each audited declaration’s file and line interval. The table distinguishes the result proved from the route used in the paper.

Degree lists determine a [scheme](lean/OnePool/DegreeLaw.lean) with node weights and size-biased edge weights. The excess degree `j` in this scheme is the check degree minus one. Its objective `J` is in nats per variable. For nonempty checks, multiplication by `d / log 2` converts it to the units in §5. The general conversion also tracks empty checks. The conditional entropy also includes an additive term independent of the trial law.

| Result or step | Lean declarations and scope |
| --- | --- |
| Theorem 1 · Finite outputs and a uniform codeword | [`OnePool.Statement.bms`](lean/OnePool/Statement.lean#L19), [`OnePool.transport`](lean/OnePool/Kernel.lean#L21), [`OnePool.code_formula`](lean/OnePool/Kernel.lean#L35), [`OnePool.plain_code`](lean/OnePool/Ensemble.lean#L49) |
| Theorem 1 · Measurable BMS and Gaussian outputs | [`Codes.Coding.step_test`](lean/LocalLimits.lean#L19), [`Codes.Coding.value_uniform`](lean/LocalLimits.lean#L39), [`Codes.Coding.graph_uniform`](lean/GraphLimits.lean#L12), [`Codes.Coding.moving`](lean/GeneralBMS.lean#L12), [`Codes.Coding.exchange`](lean/GeneralBMS.lean#L24), [`Codes.Coding.bms`](lean/GeneralBMS.lean#L38), [`Codes.Coding.gaussian`](lean/GeneralBMS.lean#L71) |
| Corollary 9 · MAP and potential thresholds | [`Codes.Density.Repeated.map_potential`](lean/OnePool/EntropyThreshold.lean#L24), [`Codes.Density.Growth.map_potential`](lean/OnePool/EntropyThreshold.lean#L77). Pointwise equality of the positive-value sets, also for simple matchings. The infimum of an empty set is +∞. |
| Corollary 9 · Basin and energy gap | [`Codes.Density.Stability.kymp_normalization`](lean/OnePool/PotentialThreshold.lean#L54), [`Codes.Density.Stability.Path.potential_gap`](lean/OnePool/PotentialThreshold.lean#L22), [`Codes.Density.Repeated.map_gap`](lean/OnePool/FullThreshold.lean#L91), [`Codes.Density.Growth.map_gap`](lean/OnePool/FullThreshold.lean#L53). The energy-gap comparison assumes entropy parametrization, degradation by Markov kernels, positive design rate and both minimum degrees at least two. The formal family uses one measurable output space Y throughout. |
| Corollary 10 · Coupled BP, strict case | [`Codes.Density.Repeated.window_threshold`](lean/OnePool/CoupledDecoder.lean#L83) uses [uniqueness](lean/OnePool/CoupledDecoder.lean#L56) and [failure](lean/OnePool/PotentialThreshold.lean#L84) as external hypotheses on the formal window recursion. The converse requires the gap threshold to be strictly below the stability threshold. |
| §2 · Conversion to conditional entropy | [`OnePool.cancel`](lean/OnePool/Charge.lean#L46), [`Codes.Density.Scheme.variation`](lean/OnePool/DegreeLaw.lean#L105), [`Codes.Density.Repeated.accounting`](lean/OnePool/SyndromeCost.lean#L64), [`Codes.Density.Repeated.coset`](lean/OnePool/Direct.lean#L46), [`Codes.Density.Repeated.divergence_identity`](lean/OnePool/Direct.lean#L71), [`Codes.Density.Repeated.affine`](lean/OnePool/Affine.lean#L67). The measurable-output coset identity follows by finite approximation. |
| Lemma 2 · Pinning and sampling | [`Sockets.placement`](lean/Sockets/Placement.lean#L17), [`Sockets.Block.independent_grid`](lean/Sockets/Pinning.lean#L96), [`Sockets.Block.pin_budget`](lean/Sockets/Pinning.lean#L66) |
| Lemma 2 · Product approximation | [`Codes.Pinning.estimate`](lean/OnePool/SingleMatching.lean#L33), [`Codes.Pinning.uniform_gain`](lean/OnePool/Vacancies.lean#L52), [`Codes.Pinning.one_matching`](lean/OnePool/SingleMatching.lean#L80). One matching with vacant positions and arbitrary output laws, uniformly over bounded new experiments. The selection proof also uses [`Sockets.Ready.panel_bound`](lean/Sockets/Panel.lean#L37), [`Sockets.Ready.panel_gains`](lean/Sockets/Panel.lean#L102), [`Sockets.Ready.mean_edge`](lean/Sockets/Concentration.lean#L94). |
| Lemma 3 and Proposition 4 · Supporting inequality and sweep | [`OnePool.replace_one`](lean/OnePool/Replacement.lean#L32), [`OnePool.info_tangent`](lean/OnePool/Info.lean#L13), [`OnePool.swap`](lean/OnePool/Tangent.lean#L58), [`OnePool.sweep`](lean/OnePool/Sweep.lean#L35), [`OnePool.unrestricted`](lean/OnePool/Unrestricted.lean#L44), [`OnePool.grouped`](lean/OnePool/Grouped.lean#L37), [`OnePool.parity_formula`](lean/OnePool/Charge.lean#L52) |
| Lemma 5 · Insertion | [`Sockets.Buffers.canonical`](lean/Sockets/Canonical.lean#L24), [`Sockets.Canonical.distinct`](lean/Sockets/Canonical.lean#L88), [`Sockets.Canonical.graph`](lean/Sockets/Expansion.lean#L60), [`Sockets.Ready.bill_bound`](lean/Sockets/Prototype.lean#L70) |
| Proposition 6 · Pointwise insertion bound | [`Codes.Density.Scheme.thinner`](lean/OnePool/Pointwise.lean#L38), [`Codes.Density.Scheme.pointwise`](lean/OnePool/Pointwise.lean#L52), [`Codes.Density.Repeated.J_units`](lean/OnePool/ListUnits.lean#L19), [`Codes.Density.Repeated.L_units`](lean/OnePool/ListUnits.lean#L24), [`Codes.Density.Repeated.insertion_bits`](lean/OnePool/ListUnits.lean#L38), [`Codes.Density.Repeated.insertion_refined`](lean/OnePool/ListUnits.lean#L91), [`Codes.Density.Repeated.direct_upper`](lean/OnePool/Direct.lean#L125), [`Codes.Density.Repeated.bounds`](lean/OnePool/FullList.lean#L14). The grouped expression is in bits per copy. |
| Proposition 6 · Direct summation | [`Codes.Density.Increment.estimate`](lean/OnePool/RawIncrement.lean#L62), [`Codes.Density.Increment.comparisons`](lean/OnePool/RawIncrement.lean#L98), [`Codes.Density.Increment.steps`](lean/OnePool/DirectSum.lean#L18), [`Codes.Density.Increment.sum`](lean/OnePool/DirectSum.lean#L44), [`Codes.Density.Repeated.thinned_input`](lean/OnePool/DirectLists.lean#L14), [`Codes.Density.Repeated.thinned_site`](lean/OnePool/DirectLists.lean#L28), [`Codes.Density.Repeated.insertion_eq_bits`](lean/OnePool/DirectLists.lean#L40), [`Codes.Density.Repeated.J_grouped`](lean/OnePool/DirectLists.lean#L62), [`Codes.Density.Repeated.sweep_lower`](lean/OnePool/DirectLists.lean#L78), [`Codes.Density.Repeated.sweep_upper`](lean/OnePool/DirectLists.lean#L104). The increment estimate is unscaled. The cost of the pins stays bounded uniformly as the vacant fraction tends to zero. |
| Theorem 1 · Direct proof for measurable BMS outputs | [`Codes.Density.Repeated.finite_comparison`](lean/OnePool/RawLimit.lean#L15), [`Codes.Density.Repeated.uniform_trial`](lean/OnePool/RawLimit.lean#L52), [`Codes.Density.Repeated.direct_limit`](lean/OnePool/RawLimit.lean#L73), [`Codes.Density.Repeated.symmetric_best`](lean/OnePool/Reflection.lean#L61), [`Codes.Density.Repeated.chosen`](lean/OnePool/Direct.lean#L110), [`Codes.Density.Repeated.direct_bms`](lean/OnePool/Direct.lean#L136), [`Codes.Density.Repeated.direct_gaussian`](lean/OnePool/Direct.lean#L164). Uniform approximation controls both the entropy and every trial value. Reflection gives a symmetric maximizer. Proposition 7 or the constant update in the unary case gives the fixed point. |
| Proposition 7 · All symmetric maximizers | [`Codes.Density.Scheme.J_diff`](lean/OnePool/Hybrid.lean#L109), [`Codes.Density.Scheme.directional_derivative`](lean/OnePool/Secants.lean#L97), [`Codes.Density.Scheme.zero_bias_expansion`](lean/OnePool/ZeroBias.lean#L90), [`Codes.Density.Scheme.leading_pos`](lean/OnePool/ZeroBias.lean#L79), [`Codes.Density.Scheme.symmetric_maximizer`](lean/OnePool/Stationary.lean#L70), [`Codes.Density.Scheme.fixed_optimum`](lean/OnePool/MeasurableApprox.lean#L66), [`Codes.Density.Scheme.unary_exception`](lean/OnePool/Stationary.lean#L87), [`Codes.Density.Scheme.unary_maximizer`](lean/OnePool/Stationary.lean#L104), [`Codes.Density.Repeated.direction_bits`](lean/OnePool/ListUnits.lean#L50), [`Codes.Density.Repeated.expansion_bits`](lean/OnePool/ListUnits.lean#L63), [`Codes.Density.Repeated.all_symmetric`](lean/OnePool/Direct.lean#L89), [`Codes.Density.Repeated.all_unary`](lean/OnePool/Direct.lean#L97). The expansion uses the lowest positive excess degree in the support. |
| §7 · Simple matchings | [`Codes.Density.Wiring.positive`](lean/OnePool/Switching.lean#L182), [`Codes.Density.Lists.mass`](lean/OnePool/Conditioned.lean#L17), [`Codes.Density.Wiring.conditional_bound`](lean/OnePool/VariancePlans.lean#L67), [`Codes.Density.Repeated.simple_transfer`](lean/OnePool/Converging.lean#L60), [`Codes.Density.Repeated.theorem_one`](lean/OnePool/Converging.lean#L77). Switchings bound the probability of simplicity away from zero. The proof does not need the asymptotic Poisson count of parallel pairs. |
| Proposition 8 · Growing lists | [`Codes.Density.Growth.finite_bms`](lean/OnePool/FiniteProfiles.lean#L92), [`Codes.Density.Growth.bms`](lean/OnePool/Converging.lean#L16), [`Codes.Density.Growth.conditioned_error`](lean/OnePool/Conditioned.lean#L60), [`Codes.Density.Growth.bounded_lists`](lean/OnePool/Conditioned.lean#L123). Growing list lengths, finite type sets, positive limiting mean degree and arbitrary positive repetition counts, including one. Both simple and unrestricted limits hold for measurable BMS outputs. |
| §8.4 · Degradation and GEXIT | [`Codes.MAP.noise_monotone`](lean/Threshold.lean#L50), [`Codes.Channel.noise_monotone`](lean/Blackwell.lean#L62), [`Codes.Density.Scheme.noise_continuity`](lean/OnePool/Noise.lean#L53), [`Codes.Density.Repeated.smooth_channel`](lean/OnePool/EntropyThreshold.lean#L51). At a differentiability point the derivative uses any maximizing law. |
| §8.2 · Stability boundary | [`Codes.Density.Stability.profitable`](lean/OnePool/Instability.lean#L123), [`Codes.Density.Stability.unstable`](lean/OnePool/StrictInstability.lean#L18), [`Codes.Density.Stability.neighborhood`](lean/OnePool/Basin.lean#L72), [`Codes.Density.Stability.strict_sites`](lean/OnePool/StrictSites.lean#L52), [`Codes.Density.Stability.compact_gap`](lean/OnePool/PotentialGap.lean#L49), [`Codes.Density.Stability.Path.earlier`](lean/OnePool/PotentialGap.lean#L122). A damped degree-two recursion and a dyadic moment estimate replace the Gaussian trial in the paper. Positive energy gap below onset is proved by compactness, including at a coincidence of the two thresholds. |
| Theorem 11 · Erasure channels | [`Codes.Simple.bec_simple`](lean/SimpleCoding.lean#L47), [`OnePool.Erasure.Statement.one_pool`](lean/Erasure/Statement.lean#L13), [`OnePool.Erasure.crossing`](lean/Erasure/Weighted.lean#L39), [`OnePool.Erasure.site_test`](lean/Erasure/Terms.lean#L24), [`OnePool.Erasure.convex_sum`](lean/Erasure/Potential.lean#L34), [`OnePool.Erasure.scalar_value`](lean/Erasure/Potential.lean#L59) |
| §8.5 · Scalar recursion | [`OnePool.Erasure.Recursion.scalar_deriv`](lean/Erasure/ScalarDerivative.lean#L38), [`OnePool.Erasure.Recursion.grad_pos`](lean/Erasure/ScalarDerivative.lean#L81), [`OnePool.Erasure.Recursion.all_fixed`](lean/Erasure/ScalarDerivative.lean#L93), [`OnePool.Erasure.Recursion.unary`](lean/Erasure/ScalarDerivative.lean#L134). Includes the nonfixed endpoint argument and the all-unary exception. |
| Corollary 12 · Optimal bit error | [`OnePool.Erasure.Binary.Code.halves`](lean/Erasure/BinaryCode.lean#L84), [`OnePool.Erasure.Binary.Code.optimal`](lean/Erasure/BinaryDecision.lean#L72), [`OnePool.Erasure.Binary.bayes`](lean/Erasure/BitFormula.lean#L28), [`OnePool.Erasure.Binary.convex`](lean/Erasure/BitFormula.lean#L65), [`OnePool.Erasure.Binary.bit_derivative`](lean/Erasure/BitFormula.lean#L48), [`OnePool.Erasure.Binary.limit_at`](lean/Erasure/BitConvergence.lean#L46), [`OnePool.Erasure.Binary.optimal_bit_limit`](lean/Erasure/BitConvergence.lean#L70). Uniform words of a linear code of prescribed length, with code law independent of the erasure probability. The LDPC specialization uses [`OnePool.Erasure.by_size`](lean/Erasure/Observed.lean#L69), [`OnePool.Erasure.bayes`](lean/Erasure/Observed.lean#L76), [`OnePool.Erasure.envelope`](lean/Erasure/Observed.lean#L82). |
| §8.6 · Degree-five checks | [`OnePool.Erasure.Five.regular_limit`](lean/Erasure/Five.lean#L244), [`OnePool.Erasure.Five.x_bracket`](lean/Erasure/Five.lean#L79), [`OnePool.Erasure.Five.rate_bracket`](lean/Erasure/Five.lean#L92), [`OnePool.Erasure.Five.below`](lean/Erasure/Five.lean#L184), [`OnePool.Erasure.Five.above`](lean/Erasure/Five.lean#L194). The [rational check](checks/erasure_check.py) independently reproduces the [enclosures](checks/erasure_check.txt). |
| §8.6 · Area and BP comparison | [`OnePool.Erasure.Five.upper_unique`](lean/Erasure/FiveBranch.lean#L87), [`OnePool.Erasure.Five.selected_deriv`](lean/Erasure/FiveBranch.lean#L114), [`OnePool.Erasure.Five.area`](lean/Erasure/FiveBranch.lean#L148), [`OnePool.Erasure.Five.separated_curves`](lean/Erasure/FiveBranch.lean#L206). The area is 2/5. Channel initialization gives a different curve on the stated interval. |

## Verification record

Lean 4.36.0, Lean4Lean and Nanoda checked one export of 1,523 theorem roots. The index covers the LDPC paper and its underlying prescribed-degree graph library. The package is self-contained.

| Namespace | Theorem roots |
| --- | ---: |
| Sockets | 303 |
| Profiles | 240 |
| OnePool.Erasure | 306 |
| OnePool | 139 |
| Codes.Channel | 37 |
| Codes.Coding | 19 |
| Codes.Compare | 20 |
| Codes.Density | 377 |
| Codes.Envelope | 4 |
| Codes.MAP | 9 |
| Codes.Pinning | 5 |
| Codes.Pools | 26 |
| Codes.Simple | 38 |
| **Total** | **1,523** |

The archive contains 488 source modules plus [Release.lean](lean/Release.lean) for imports and [Audit.lean](lean/Audit.lean) for the axiom audit. A root is a named theorem exported with its dependencies. The [verification record](VERIFICATION.txt) identifies the toolchain, gives the axiom dependencies of each root and records the standalone export digest. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. The export check confirms a proof term for each root. Lean4Lean counted 54,176 declarations including dependencies.

### Reading the threshold certificate

The graph theorem [for repeated lists](lean/OnePool/Converging.lean) and its [limiting-profile version](lean/OnePool/Conditioned.lean) supply the attaining fixed point. The [channel family](lean/OnePool/FullThreshold.lean#L18) requires the two conditional laws to be symmetric, the parameter to be the conditional entropy in bits and the noisier channel to be a garbling. These data produce the [single-system path](lean/OnePool/PotentialGap.lean) used to compare the two thresholds. The uncoupled equalities use no spatial-coupling assumption.

At the stability boundary the proof uses the [even-moment deficits](lean/OnePool/Defects.lean) of a trial law. If no trial gave a positive second variation, a damped degree-two update would force the quadratic sum of those deficits to decay faster than the squared Bhattacharyya parameter. The dyadic bound [`Codes.Density.Stability.spectral_test`](lean/OnePool/MomentBlocks.lean#L103) rules this out. The resulting trial is mixed with a perfect message in [`Codes.Density.Stability.unstable`](lean/OnePool/StrictInstability.lean#L18), which gives strictly positive Bethe entropy.

The [coupled recursion](lean/OnePool/Window.lean) starts at zero bias. A chain of 2N sections has 2N + w − 1 check positions, with perfect incoming messages from outside the chain. Lean proves [`Codes.Density.Stability.Coupled.coupled_limit`](lean/OnePool/Window.lean#L148), [`Codes.Density.Stability.Coupled.fixed_outcome`](lean/OnePool/Window.lean#L235), [`Codes.Density.Stability.Coupled.ordering`](lean/OnePool/Window.lean#L201), including monotonicity in the channel parameter. The first cited input gives uniqueness of the perfect fixed point at every length for all sufficiently large widths below the gap threshold. The second gives failure at every fixed width for all sufficiently large lengths above it, subject to the strict stability condition. For every tolerance the conclusion holds for all sufficiently large widths, and at each such width for all sufficiently large lengths. Monotonicity in length, which gives the individual inner limits, is established in the paper. These inputs are arguments of the theorem, not added axioms.

## Reproduction

Run from the root of the unpacked release. The manifest covers every supplied file except itself. On Linux, `sha256sum -c SHA256SUMS` is equivalent.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
python3 -B checks/run.py
```

The checks use Python 3.10 or later and the standard library. The runner includes a clean three-pass rebuild using pdfLaTeX via ./build.sh --check. Run ./build.sh without --check to regenerate the PDF after source changes.

The reference build used TeX Live 2026, pdfTeX 1.40.29, LaTeX 2026-11-01, `amsart` 2.20.6 with Latin Modern and TikZ. Matching the TeX distribution and fonts matters for byte identity. The bibliography is in the source. The archive link in the paper points to this version on Zenodo.

**Build and audit.** Install Elan and Git. The first run needs network access to fetch the pinned dependencies. The script runs Lake and Lean, then checks the root list and fails on any axiom outside the allowlist. Omit `--cache` when dependencies are already built.

```sh
./lean/verify.sh --cache
```

The [toolchain](lean/lean-toolchain) selects Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The [Lake manifest](lean/lake-manifest.json) pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies.

**Export and replay.** For this step, supply Python 3 and compatible builds of `leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin` in the pinned toolchain's `bin` directory. The checkers must support export format 3.1.0. The script creates one temporary proof export, validates its records, runs all three checkers on it and removes the export. For a first build and replay in one command use `./lean/verify.sh --cache --replay`.

```sh
./lean/verify.sh --replay
```

**Independent checks.** The mathematical arguments in the paper are independent of these diagnostics.

- [Erasure example](checks/erasure_check.py) checks the rational endpoints by substitution, the area polynomial by exact interpolation, and the comparison point 128/225. [Directional derivative](checks/update_check.py) checks the single-bit calculation including zero bias. The runner compares both outputs byte for byte with their accompanying text files.
- [Erasure curves](checks/curves.py) checks all 402 vertices of the two curves in Section 8.6 against rational evaluations. Run `python3 -B checks/curves.py --write` to regenerate [the TikZ coordinates](tex/curves.tex).
- [Small codes](checks/finite_codes.py) exhausts seven labelled matching profiles, tests the syndrome and divergence identities for BMS examples, enumerates BEC kernels over the rationals, checks the insertion bijection and tests moment inequalities at odd and even degrees. It also checks the residual rank substitution, a nonsymmetric example and the Gaussian ratio numerically. A fixed-size list illustrates why Proposition 8 requires growing lengths.
- [Rank simulation](checks/rank_sample.py) compares normalized nullities for the (3,5) ensemble at lengths 500 and 2000 to the scalar maximum on a grid. The seed is fixed. Each row uses 48 samples. The reported standard errors quantify sampling uncertainty, excluding finite-size bias and grid error. No conclusion relies on a Monte Carlo tolerance.
- [Statement checks](checks/statements.py) compare all 21 printed declaration excerpts against the Lean sources modulo whitespace and compare the replay metadata and digest with the log. [Reference checks](checks/references.py) compare the manuscript with the final TeX auxiliary file. The scripts do not replay kernels or authenticate external mathematical claims.

## Citation and rights

Amund S. Erichsen, *The replica formula for irregular LDPC codes on symmetric channels*, preprint, version 1.1.0, December 2026.
[doi:10.5281/zenodo.25395019](https://doi.org/10.5281/zenodo.25395019) · [GitHub release](https://github.com/aserich/math/releases/tag/ldpc-v1.1.0)

Copyright © 2026 Amund S. Erichsen. All rights reserved in the manuscript and LaTeX sources.
The [MIT license](LICENSE-MIT.txt) applies only to the author's Lean source files,
Python scripts and shell scripts. Third-party dependencies retain their own licenses.
