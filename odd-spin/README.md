# Cavity fixed points and the Mézard–Parisi formula for diluted spin glasses

Amund S. Erichsen · amund.s.erichsen@proton.me

[Read the paper](odd-spin.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25421389) · [BibTeX](citation.bib) · [LaTeX source](tex/odd-spin.tex) · [Verification record](VERIFICATION.txt) · [Checksums](SHA256SUMS)

For each odd arity $p\ge3$, Panchenko's lower bound $f\ge\inf J$ is
strict for some finite connectivity and positive temperature. The graph
pressure is the least value of $J$ at a cavity fixed point. With fair
unit couplings, the proof chooses $b>0$ and works for **all sufficiently
small** $a>0$ at $\lambda=b^2/a^2$ and $\beta=\operatorname{artanh}a$.
It does not assert strictness at every point of the phase diagram.

**Start with [`Statement.corollary_one_one`](lean/odd-spin/OddSpin/Separation.lean#L19).** Its only inputs are
the arity, oddness and $p\ge3$. The theorem gives the normalized limit of
the actual graph pressures, a minimizing fixed point represented by a
one-step mark $X$, and a second mark $Y$ on the same mesh with strictly
smaller value. The infimum ranges over all finite meshes. The statement
also identifies it with the minimum over the compact moment space.

- [The three formal statements and their definitions](#exact-source-statements)
- [Proof dependencies by lemma](#paper-to-lean)
- [Independent replay, including the single-corollary run](#optional-local-replay)
- [Source comparison for the Lean 4.36.0 port](lean/odd-spin/compat/README.md)

- **Part I.** Theorem 1 identifies the least value at a cavity fixed point.
  Section 5 uses a single change from `N` to `N+1`. Sections 7–8 treat
  general tables, random literals, Max-XOR and Max-3-SAT.
- **Part II.** Theorem 2 gives the perturbation under a quantitative
  nondegeneracy condition. Theorem 3 supplies the required one-step
  minimizer. The crucial steps are the time variation in Lemma 12.1
  and the relative error estimate in Proposition 12.3.
- **Appendices.** Appendix A derives prescribed-tree concentration.
  Appendix B describes the scope of the kernel checks.

The original game maximizes over physical marks. A constant mark equal
to one can give contact at a boundary point without being fixed
(Remark 6.4). The envelope in Figure 1 uses the supporting planes
in (6.4)–(6.5). Proposition 6.3 proves the exact contact criterion for
that extension. The two envelopes have the same minimum.

## Scope of verification

Lean's kernel, Lean4Lean and Nanoda each accepted the proof exports.
The audit permits `propext`, `Classical.choice` and `Quot.sound`.
The last column counts declarations including dependencies, as reported
by Lean4Lean. The rows overlap.

| Proof export | Toolchain | Roots | Declarations |
| --- | --- | ---: | ---: |
| [Original finite game](lean/finite-game/Audit.lean), existing record | Lean 4.34.1 | 96 | 65,754 |
| [Full OddSpin audit](lean/odd-spin/Audit.lean), including Part II | Lean 4.36.0 | 374 | 73,574 |
| [Corollary 1.1 alone](lean/odd-spin/OddSpin/Separation.lean), fresh export | Lean 4.36.0 | 1 | 68,062 |

**How the two parts join.** The 4.36.0 project compiles a source
[port of the finite-game proof](lean/odd-spin/compat/) and the needed
Family 221 library. Its [`Link.actual_pressure`](lean/odd-spin/OddSpin/ActualGraph.lean#L72) identifies the two finite
graph conventions, [`Link.physical_equilibrium`](lean/odd-spin/OddSpin/PhysicalLimit.lean#L71) combines the pressure
limit and the cavity equation, and [`Statement.pressure_is_least`](lean/odd-spin/OddSpin/SelectedPressure.lean#L22) gives
the fixed-point minimum. No declaration imported from a different kernel
is assumed. The separate 4.34.1 source tree and record are unchanged.

**Scope.** The end-to-end result concerns fair signs in the weak-coupling
regime of Corollary 1.1. The certificate covers both the uniform-seed
functional and, after the classical cascade averaging rule, the positive-level
recursion with the counting normalization in [Panchenko, (2.6)–(2.11)](https://arxiv.org/abs/2610.39545).
It does not formalize that external random-weight identity. The extension to
all integrable symmetric couplings, the supporting-plane envelope in
Proposition 6.3, the general signed tangent criterion and the energetic
payoff (8.1) remain arguments in the text.

## Paper to Lean

### Part II and its inputs

The table gives checked statements, including standalone versions of
estimates for which the final proof uses only a special case. Module
links point to the source line. All names in this table start with
`OddSpin.`.

| Paper | Formal declarations |
| --- | --- |
| Equation (1.2). Poisson graph, signs, counting and subtraction | [`Physical.interaction`](lean/odd-spin/OddSpin/PressureBridge.lean#L24), [`Physical.logZ`](lean/odd-spin/OddSpin/PressureBridge.lean#L27), [`Physical.expectedLogZ`](lean/odd-spin/OddSpin/PressureBridge.lean#L30), [`Physical.counting`](lean/odd-spin/OddSpin/PressureBridge.lean#L33), [`Physical.shift`](lean/odd-spin/OddSpin/PressureBridge.lean#L36), [`Physical.normalized`](lean/odd-spin/OddSpin/PressureBridge.lean#L38) |
| Theorem 1 for weak fair signs. Finite-game comparison and limit | [`Link.actual_pressure`](lean/odd-spin/OddSpin/ActualGraph.lean#L72), [`Link.limit`](lean/odd-spin/OddSpin/PartOne.lean#L26), [`Link.dictionary`](lean/odd-spin/OddSpin/UniformStar.lean#L89), [`Link.limit_point`](lean/odd-spin/OddSpin/ContactGame.lean#L73), [`Link.best`](lean/odd-spin/OddSpin/PhysicalLimit.lean#L51), [`Link.physical_equilibrium`](lean/odd-spin/OddSpin/PhysicalLimit.lean#L71), [`Statement.pressure_is_least`](lean/odd-spin/OddSpin/SelectedPressure.lean#L22) |
| Lemma 2.2. Projection to a coarser mesh | [`Tree.compress`](lean/odd-spin/OddSpin/Compress.lean#L100), [`Layer.projection_to_fewer_levels`](lean/odd-spin/OddSpin/RefineProjection.lean#L61), [`Layer.projection_from_closure`](lean/odd-spin/OddSpin/RefineProjection.lean#L90), [`Literal.projection_onto_mesh`](lean/odd-spin/OddSpin/MarkedHierarchy.lean#L130) |
| Lemma 6.1 and (6.1)–(6.2). Compactness, products and changes of time | [`Layer.domain`](lean/odd-spin/OddSpin/TreeCompact.lean#L65), [`Literal.closure_iff`](lean/odd-spin/OddSpin/MarkedHierarchy.lean#L114), [`Layer.compact_in_mean_square`](lean/odd-spin/OddSpin/HilbertMesh.lean#L59), [`Layer.domain_convex`](lean/odd-spin/OddSpin/DomainMean.lean#L21), [`Layer.domain_mul`](lean/odd-spin/OddSpin/BoxAlgebra.lean#L86), [`Layer.domain_acts`](lean/odd-spin/OddSpin/TimeGrid.lean#L118), [`Layer.undo`](lean/odd-spin/OddSpin/TimeGrid.lean#L110), [`Layer.time_estimate`](lean/odd-spin/OddSpin/TimeModulus.lean#L52) |
| Theorem 2. Conditional roots, tilt and edge cost | [`Literal.ConditionallySymmetric`](lean/odd-spin/OddSpin/ConditionalLaw.lean#L17), [`OneStep.gram`](lean/odd-spin/OddSpin/RootLaw.lean#L89), [`OneStep.good`](lean/odd-spin/OddSpin/RootLaw.lean#L90), [`OneStep.choose_tilt`](lean/odd-spin/OddSpin/ChooseTilt.lean#L121), [`OneStep.debias`](lean/odd-spin/OddSpin/Groups.lean#L78), [`OneStep.edge_cost`](lean/odd-spin/OddSpin/EdgeIntegral.lean#L148) |
| Theorem 2. Site drop, uniform comparison and pressure consequence | [`OneStep.pair_gain`](lean/odd-spin/OddSpin/PairLoss.lean#L112), [`OneStep.site_loss`](lean/odd-spin/OddSpin/PoissonLoss.lean#L91), [`OneStep.separation`](lean/odd-spin/OddSpin/Mechanism.lean#L68), [`Literal.conditional_separation`](lean/odd-spin/OddSpin/ConditionalSeparation.lean#L20), [`Literal.conditional_pressure_gap`](lean/odd-spin/OddSpin/MinimizerCost.lean#L46) |
| Lemma 10.1. Finite trees, Gaussian comparison and stability under refinement | [`Layer.thermal_limit`](lean/odd-spin/OddSpin/ThermalLimit.lean#L93), [`Layer.finite_comparison`](lean/odd-spin/OddSpin/MeshResponse.lean#L113), [`Layer.Rises.lipschitz`](lean/odd-spin/OddSpin/PrescribedHeat.lean#L51), [`Layer.Rises.near`](lean/odd-spin/OddSpin/JointLimit.lean#L56), [`Layer.weighted_gradient`](lean/odd-spin/OddSpin/ExactGradient.lean#L108) |
| Lemma 10.2. Uniform Hessian and integrated linear response | [`Layer.uniform_hessian`](lean/odd-spin/OddSpin/Leading.lean#L63), [`Layer.test_form`](lean/odd-spin/OddSpin/ProjectionTests.lean#L75), [`Layer.linear_response`](lean/odd-spin/OddSpin/LinearResponse.lean#L16), [`Layer.span_response`](lean/odd-spin/OddSpin/LinearResponse.lean#L58), [`Layer.has_chord`](lean/odd-spin/OddSpin/ExactTest.lean#L17) |
| Lemma 11.1. Gaussian flow, one-step support and stability | [`Heat.flow`](lean/odd-spin/OddSpin/HeatFlow.lean#L100), [`Heat.variation`](lean/odd-spin/OddSpin/DenseTangent.lean#L90), [`Heat.find_reference`](lean/odd-spin/OddSpin/FindReference.lean#L64), [`Heat.dense_point`](lean/odd-spin/OddSpin/DenseStability.lean#L76), [`Heat.Reference.variance_support`](lean/odd-spin/OddSpin/VariancePotential.lean#L48), [`Heat.strict_one_step`](lean/odd-spin/OddSpin/VariancePotential.lean#L73) |
| Lemma 12.1. Movement of the split and exclusion of a plateau | [`Heat.Reference.euler`](lean/odd-spin/OddSpin/EulerTest.lean#L35), [`Heat.Reference.no_plateau`](lean/odd-spin/OddSpin/MoveLimit.lean#L35), [`Moment.locate`](lean/odd-spin/OddSpin/TimeReduction.lean#L51), [`Layer.splitMass_eq`](lean/odd-spin/OddSpin/AllMinima.lean#L87), [`Layer.every_selection`](lean/odd-spin/OddSpin/AllMinima.lean#L109) |
| Lemma 12.2. Mean-zero directions on the high plateau | [`Replica.replicon`](lean/odd-spin/OddSpin/Replicon.lean#L41), [`Replica.replicon_L2`](lean/odd-spin/OddSpin/ReplicaL2.lean#L36), [`Replica.perturbed`](lean/odd-spin/OddSpin/Replicon.lean#L92) |
| Proposition 12.3. Exact projection for every minimizing fixed point | [`Moment.exact_projection`](lean/odd-spin/OddSpin/Contraction.lean#L64), [`Moment.projection_and_moments`](lean/odd-spin/OddSpin/Profiles.lean#L61), [`Layer.project_one`](lean/odd-spin/OddSpin/PhaseReal.lean#L76), [`Layer.least_iff_solution`](lean/odd-spin/OddSpin/AllMinima.lean#L35), [`Layer.project_every`](lean/odd-spin/OddSpin/AllMinima.lean#L65), [`Layer.every_selection`](lean/odd-spin/OddSpin/AllMinima.lean#L109) |
| Theorem 3. Tilted Gaussian moments and realization by uniforms | [`OneStep.gaussianMoment`](lean/odd-spin/OddSpin/TiltedNormal.lean#L30), [`OneStep.error`](lean/odd-spin/OddSpin/GramMargin.lean#L91), [`Literal.HasOneStepLaw`](lean/odd-spin/OddSpin/SampleMoments.lean#L20), [`Literal.ExactPhase`](lean/odd-spin/OddSpin/UniformPhase.lean#L17), [`Statement.directing_phase`](lean/odd-spin/OddSpin/PartTwo.lean#L38), [`Literal.realize_phase`](lean/odd-spin/OddSpin/UniformPhase.lean#L31), [`Statement.exact_one_step`](lean/odd-spin/OddSpin/PartTwo.lean#L58) |
| Deduction of the signed competitor on the same mesh | [`OneStep.gaussian_form_pos`](lean/odd-spin/OddSpin/TiltedNormal.lean#L102), [`OneStep.most_good`](lean/odd-spin/OddSpin/GramMargin.lean#L136), [`Literal.ExactPhase.gap`](lean/odd-spin/OddSpin/UniformPhase.lean#L50), [`Statement.one_step_witness`](lean/odd-spin/OddSpin/PartTwo.lean#L66) |
| The two minima. Finite prefix, diagonal cost and closure | [`Literal.unrestricted_finite`](lean/odd-spin/OddSpin/FinitePrefix.lean#L105), [`Literal.mesh_identity`](lean/odd-spin/OddSpin/BorelSite.lean#L68), [`Statement.fixedValues`](lean/odd-spin/OddSpin/SelectedPressure.lean#L18), [`Statement.allValues`](lean/odd-spin/OddSpin/BothMinima.lean#L20), [`Statement.unrestricted_is_least`](lean/odd-spin/OddSpin/BothMinima.lean#L48), [`Statement.separation_of_minima`](lean/odd-spin/OddSpin/BothMinima.lean#L73) |
| Corollary 1.1. Finite parameters and the full small-$a$ assertion | [`Statement.strict_at_finite_parameters`](lean/odd-spin/OddSpin/PartTwo.lean#L99), [`Statement.corollary_one_one`](lean/odd-spin/OddSpin/Separation.lean#L19) |
| Positive first exponent and counting normalization | [`Literal.log_moment_zero`](lean/odd-spin/OddSpin/PositiveLevels.lean#L23), [`Literal.unrestricted_positive`](lean/odd-spin/OddSpin/PositiveLevels.lean#L176), [`Literal.independent_roll`](lean/odd-spin/OddSpin/Factorization.lean#L47), [`Literal.PositiveTrial.functional_eq`](lean/odd-spin/OddSpin/CountShift.lean#L65), [`Literal.positive_identity`](lean/odd-spin/OddSpin/PositiveGap.lean#L21), [`Literal.strict_counting_bound`](lean/odd-spin/OddSpin/PositiveGap.lean#L49) |

### How to read Part II

1. **The experiment.** A clause consists of a fair sign and $p$
   independent uniform indices, with repetitions allowed. Conditioning on
   the Poisson count gives a uniform finite sum. `Physical.normalized`
   subtracts $\log 2+\lambda\log\cosh\beta$ from the counting pressure.
   The change of Boolean convention is a bijection in [`Link.sign_eq`](lean/odd-spin/OddSpin/ActualGraph.lean#L26).
   In the OddSpin statements $p$ is the full arity. The analytic proofs
   often set $k=p-1$, $c=p b^2$ and $a=\tanh\beta$.
2. **The competing trials.** A `FiniteTrial` with $r$ strictly ordered
   exponents has a measurable mark on $r+1$ uniforms. `roll` uses the
   log mean at each positive exponent. `cascade` averages the private root.
   The infinite sequence in `Trial` is an implementation of this finite
   recursion with zero padding. [`Literal.prefix_cost`](lean/odd-spin/OddSpin/FinitePrefix.lean#L89) proves the exact
   prefix reduction. `PositiveTrial` uses $r\ge1$ positive levels and $r$
   uniforms, with no private root. Moving the extra root to exponent
   $t\downarrow0$ preserves the infimum. The two independent Poisson means
   in that convention are $p\lambda$ and $(p-1)\lambda$.
3. **Fixed points.** The compact representation uses the even coordinates
   $2,4,\ldots$ of the genealogical array. `Same` means equality almost
   everywhere at each order. The pair profile has a monotone representative.
   `LeastFixed` asks for the cavity equation and compares the diagonal cost
   with every other fixed point. The projection in Lemma 2.2 is obtained
   from empirical samples and compactness of nested laws.
4. **Uniformity in the exponent.** In Theorem 2 the positive constants
   and the small-$a$ neighbourhood are chosen before $m$ and the mark.
   Conditional symmetry need only hold almost everywhere over the root.
   The Gram test is $\kappa\Vert v\Vert^2\le v^{\mathsf T}M_\mu v$ for
   every three-vector. The signed perturbation gives the powers
   $a^{12-8/p}$ and $a^{12}$ in (9.1) throughout
   $[\eta,1-\eta]$, including $m<1/2$.
5. **Exact one-step structure.** The dense proof uses deterministic
   Gaussian heat kernels and tilted expectations to establish the strict
   support and stability tests of Lemma 11.1. In particular,
   [`Heat.variation`](lean/odd-spin/OddSpin/DenseTangent.lean#L90) derives the dense variation without a stochastic
   calculus library. The projection estimate in Proposition 12.3 forces equality
   with the projected trial for all sufficiently small $a$. The exponent
   is the mass of the pair profile below $q_*/2$. The limiting moments
   use a centered Gaussian of variance $v_*$ weighted by
   $\cosh^{m_*}$, with the normalization included. `OneStep.error` is
   the mean square over the root for each fixed even moment.
6. **Strict inequality.** [`Literal.ExactPhase.gap`](lean/odd-spin/OddSpin/UniformPhase.lean#L50) applies Theorem 2
   to the same family of marks that attains the pressure in Theorem 3.
   The positive Gram bound only needs convergence of the first five even
   moments. Since $12-8/p<12$, the site gain eventually dominates the
   edge cost. [`Statement.corollary_one_one`](lean/odd-spin/OddSpin/Separation.lean#L19) keeps both witnesses and
   the finite-graph limit in one statement.

### Finite-game results and auxiliary calculations

All identifiers below link to their definitions or statements in the
supplied sources. A line suffix such as `#L25` is the source line for
readers using a local editor. The audit files give the full namespaces.

| Paper | Source and scope |
| --- | --- |
| Sections 1 and 7. Uniform spins, random log table, extensive value | [`Spin`](lean/family-221/OAI/Probability/DilutedSpin/Model.lean#L10), [`Table`](lean/finite-game/Secant.lean#L21), [`pressureList`](lean/finite-game/Extract.lean#L55), [`poissonGraph`](lean/finite-game/PoissonGraph.lean#L34) |
| Sections 1–2. Real fields, hierarchies and grid | [`Hierarchy`](lean/family-221/OAI/Probability/DilutedSpin/Model.lean#L98), [`logMean`](lean/family-221/OAI/Probability/DilutedSpin/Model.lean#L105), [`gridExponents`](lean/family-221/OAI/Probability/DilutedSpin/FullCubeConditionalContinuity.lean#L15), [`FiniteHierarchy`](lean/family-221/OAI/Probability/DilutedSpin/FiniteHierarchyDense.lean#L62) |
| Section 3. Joining, midpoint and strictness with the indicated inputs | [`Join.join_weights`](lean/odd-spin/OddSpin/Gram.lean#L22), [`Join.sign_series`](lean/odd-spin/OddSpin/Gram.lean#L29), [`Join.Joining.midpoint`](lean/odd-spin/OddSpin/Joining.lean#L89), [`Join.Expansion.concave`](lean/odd-spin/OddSpin/Joining.lean#L100), [`Join.Expansion.strict`](lean/odd-spin/OddSpin/Strict.lean#L84) |
| Sections 3 and 7. Finite-control Gram and tangent bounds | [`fairGram`](lean/finite-game/FairGram.lean#L65), [`site_tangent`](lean/finite-game/FirstVariation.lean#L51), [`stationary_upper`](lean/finite-game/Stationary.lean#L62) |
| Lemma 4.1. Score bound near the maximum | [`fluctuation`](lean/finite-game/ContactVariation.lean#L30), [`contact_coordinate`](lean/finite-game/ContactTheorem.lean#L27), [`robust_error`](lean/finite-game/ContactRobust.lean#L29), [`exists_maximum`](lean/finite-game/ContactTheorem.lean#L22) |
| Lemma 4.2 and Appendix A. Varying systems and prescribed paths | [`Family`](lean/finite-game/Prescribed.lean#L30), [`prescribed_trees`](lean/finite-game/Prescribed.lean#L1626), [`all_trees`](lean/finite-game/ContactTheorem.lean#L60) |
| Appendix A. Selected coefficient calculations | [`Tree.coefficients`](lean/odd-spin/OddSpin/TwoLeaf.lean#L17), [`Tree.absolute_weight`](lean/odd-spin/OddSpin/TwoLeaf.lean#L37), [`Tree.signed_classes`](lean/odd-spin/OddSpin/TwoLeaf.lean#L45), [`Tree.singleton`](lean/odd-spin/OddSpin/TwoLeaf.lean#L56), [`Tree.polarized_bound`](lean/odd-spin/OddSpin/TwoLeaf.lean#L62), [`Tree.retain`](lean/odd-spin/OddSpin/TwoLeaf.lean#L74) |
| Lemma 4.3. Uniform insertion and approximation | [`insertion_at_penalized_maxima`](lean/finite-game/ContactTheorem.lean#L70), [`reservoir_insertion`](lean/finite-game/ContactRobust.lean#L92), [`finite_comparison`](lean/finite-game/Compare.lean#L39), [`physical_approximation`](lean/finite-game/ApproxLimit.lean#L56) |
| Proposition 5.1. Secant and successive replacements | [`Contact.product_secant`](lean/odd-spin/OddSpin/Secant.lean#L67), [`best_direction`](lean/finite-game/Secant.lean#L85), [`Replacement.uniform_move`](lean/finite-game/UniformMove.lean#L42), [`replace_one`](lean/finite-game/OneMove.lean#L42), [`replace_all`](lean/finite-game/Trajectory.lean#L47) |
| Proposition 5.1. Endpoint, count transfer and upper bound | [`terminal_endpoint`](lean/finite-game/Thin.lean#L83), [`Counts.poisson_site`](lean/finite-game/Coupling.lean#L53), [`finite_game`](lean/finite-game/Reference.lean#L19), [`finite_poisson_game`](lean/finite-game/PoissonGraph.lean#L50), [`poisson_upper`](lean/finite-game/PoissonUpper.lean#L29) |
| Proposition 5.2. Insertions at the new and old sites | [`predict_star`](lean/finite-game/StarQuestion.lean#L51), [`predict_old`](lean/finite-game/OldTest.lean#L61), [`predict_bonds`](lean/finite-game/PredictExtra.lean#L50), [`test_criterion`](lean/finite-game/TestCriterion.lean#L61), [`cavity_criterion`](lean/finite-game/CavityCriterion.lean#L25) |
| Proposition 5.2. Increment and exchange comparison | [`Bulk.step_bound`](lean/finite-game/BulkStep.lean#L44), [`Bulk.exchange_bound`](lean/finite-game/BulkSwap.lean#L24), [`Bulk.increment`](lean/finite-game/ReadBounds.lean#L36), [`Bulk.exchange`](lean/finite-game/ReadBounds.lean#L27), [`Contact.response_norm`](lean/odd-spin/OddSpin/Secant.lean#L44) |
| Theorem 1. Signed model in the two normalizations | [`signedTable`](lean/finite-game/FairModel.lean#L43), [`signed_formula`](lean/finite-game/SignedFormula.lean#L34), [`counting_formula`](lean/finite-game/SignedFormula.lean#L42), [`signed_stationary`](lean/finite-game/StationaryFormula.lean#L65) |
| Section 7. Input relabeling and reversal of one spin | [`Symmetric`](lean/finite-game/Symmetry.lean#L24), [`Reversible`](lean/finite-game/Reversal.lean#L53), [`pay`](lean/finite-game/Letter.lean#L40) |
| Section 7. Trial edge, field, open position and distribution over controls | [`edge`](lean/finite-game/Secant.lean#L40), [`field`](lean/finite-game/Secant.lean#L48), [`control`](lean/finite-game/Secant.lean#L46), [`Menu`](lean/finite-game/Game.lean#L32) |
| Equation (7.2). Game and limiting value | [`intensity`](lean/finite-game/Game.lean#L23), [`game`](lean/finite-game/Game.lean#L46), [`upperValue`](lean/finite-game/Extrema.lean#L56), [`gameValue`](lean/finite-game/SignedFormula.lean#L20) |
| Proposition 7.1. Pressure and stationarity | [`poisson_formula`](lean/finite-game/SignedFormula.lean#L25), [`mp`](lean/finite-game/StationaryClass.lean#L46), [`Balanced`](lean/finite-game/StationaryClass.lean#L51), [`values`](lean/finite-game/StationaryClass.lean#L55), [`stationary_formula`](lean/finite-game/StationaryFormula.lean#L61) |
| Corollary 7.2. Independent signs and permuted trial table | [`signed`](lean/finite-game/Reorder.lean#L55), [`trialTable`](lean/finite-game/Reorder.lean#L58), [`pressure_shuffle`](lean/finite-game/Unshuffle.lean#L59), [`literal_formula`](lean/finite-game/Unshuffle.lean#L64) |
| Corollary 8.1. Score, temperature bounds and optimization | [`Admissible`](lean/finite-game/Objective.lean#L33), [`opt`](lean/finite-game/Objective.lean#L27), [`solution`](lean/finite-game/Optimum.lean#L24), [`CSP.solution_bracket`](lean/finite-game/Optimum.lean#L29), [`CSP.energy_game`](lean/finite-game/Optimum.lean#L55), [`max_csp`](lean/finite-game/Optimum.lean#L75), [`distinct_csp`](lean/finite-game/Predicates.lean#L61) |
| Corollary 8.1. Predicates and disjunction | [`score`](lean/finite-game/Predicates.lean#L24), [`maxCount`](lean/finite-game/Predicates.lean#L29), [`max_predicate`](lean/finite-game/Predicates.lean#L67), [`max_three_sat`](lean/finite-game/Predicates.lean#L83) |
| Corollary 8.2. Signed energy and satisfaction count | [`solution`](lean/finite-game/GroundLimit.lean#L20), [`satValue`](lean/finite-game/GroundLimit.lean#L23), [`maxXOR`](lean/finite-game/Solutions.lean#L32), [`Ground.solution_bracket`](lean/finite-game/GroundLimit.lean#L27), [`signed_ground_state`](lean/finite-game/MaxXOR.lean#L20), [`signed_XOR`](lean/finite-game/MaxXOR.lean#L26), [`signed_distinct`](lean/finite-game/DistinctLimit.lean#L46) |
| Section 8. Count and location conventions | [`error`](lean/finite-game/MeanLimit.lean#L23), [`distance`](lean/finite-game/Distance.lean#L31), [`distinctLaw`](lean/finite-game/Distinct.lean#L21), [`Ground.collision_prob`](lean/finite-game/Collision.lean#L62) |
| Theorem 2. First and third moments and edge error | [`Twist.cancel_13`](lean/odd-spin/OddSpin/Twist.lean#L46), [`Twist.residual_135`](lean/odd-spin/OddSpin/Twist.lean#L55), [`Twist.group_moment`](lean/odd-spin/OddSpin/Moments.lean#L19), [`Twist.edge_expectation`](lean/odd-spin/OddSpin/Moments.lean#L59), [`Twist.edge_identity`](lean/odd-spin/OddSpin/Twist.lean#L99), [`Twist.edge_bound`](lean/odd-spin/OddSpin/Twist.lean#L116) |
| Theorem 2. Site coefficients, projected remainder and Jensen gap | [`Twist.mixed_coeff`](lean/odd-spin/OddSpin/Twist.lean#L62), [`Twist.mixed_scale`](lean/odd-spin/OddSpin/Twist.lean#L70), [`Twist.projected_bound`](lean/odd-spin/OddSpin/Bivariate.lean#L118), [`Twist.signed_site`](lean/odd-spin/OddSpin/SiteEstimate.lean#L77), [`Twist.signed_average`](lean/odd-spin/OddSpin/Uniform.lean#L40), [`Twist.fourGap_lower`](lean/odd-spin/OddSpin/SignGap.lean#L36) |
| Theorem 2. Conditional comparison, including the special cubic estimates | [`Twist.common_loss`](lean/odd-spin/OddSpin/Uniform.lean#L73), [`Twist.uniform_threshold`](lean/odd-spin/OddSpin/Uniform.lean#L52), [`Twist.integrated_separation`](lean/odd-spin/OddSpin/Average.lean#L71), [`Twist.cubic_constant`](lean/odd-spin/OddSpin/Cubic.lean#L31), [`Twist.cubic_site`](lean/odd-spin/OddSpin/Cubic.lean#L57), [`Twist.cubic_separation`](lean/odd-spin/OddSpin/Cubic.lean#L70) |

### Reading the statements

- **Indices.** In `finite-game`, `p` counts the other arguments of a clause.
  Its arity is `p+1`. The code's `d` equals the paper's λ and
  `intensity p d` is the paper's mean degree. Its `L` counts auxiliary
  levels, so the paper's uniform grid has `L+1` steps in this convention.
  A Boolean spin is +1 on true and −1 on false. The auxiliary convention
  of at least one vertex affects only size zero.
- **Units and signs.** The log partition function in `pressureList` uses a
  uniform prior. For signed products its limit per spin equals
  `f + λ log cosh β`. The counting convention adds `log 2`.
  Lean's `fieldVal` and `edge` are mean logs. The corresponding costs in
  the paper are their negatives. Consequently `siteVal − intensity × fieldVal + d × edge` gives the table game (7.2).
- **Trials.** `Hierarchy 0` is the real field line. Successor levels take
  probability laws with the weak topology. The mark is the hyperbolic
  tangent of a field. Endpoints in the text are obtained by limits.
  `FiniteHierarchy` imposes finite branching, with real probabilities.
  The label type `κ` is finite, nonempty and uniform. `Symmetric` permits
  relocation of the open slot by permuting labels. `Reversible` implements
  a flip of the open spin. The law symmetries in Proposition 7.1 give these
  permutations by matching equally numerous copies of each table.
- **Stationarity.** `gameValue` is defined by a lower limit. The formula
  proves convergence. `Balanced` tests every individual control with a
  common tolerance. `Stationary.values` takes limits of the diagonal
  values as the grid depths diverge and the tolerances vanish. `IsLeast`
  includes attainment in this limiting class. The 4.36.0 bridge above proves the compact
  fixed-point minimum in the regime needed for Part II.
- **Optimization.** In `Ground.error`, `true` fixes the number of clauses at
  ⌊λN⌋ and `false` draws a Poisson count of mean λN. The expectation of
  the absolute deviation is divided by N. `bondLaw` allows repeated inputs.
  `distinctLaw` conditions on injectivity within a clause when possible.
  `Ground.solution` is an energy per spin. `satValue` converts it to the
  maximum number of satisfied equations per spin. `CSP.Admissible` bounds
  the score by one in absolute value. `CSP.trialTable` supplements the
  physical random literals with a permutation of argument positions.
- **Earlier estimates.** The conditional `Twist.integrated_separation`
  retains its original $m\ge1/2$ hypothesis. The general proof uses
  `OneStep.separation`. The special cubic estimates remain available as
  separate calculations.

## Exact source statements

The blocks copy the declaration headers through the conclusion. Proof
terms are omitted. These are excerpts within their original imports,
namespaces and local instances. Click the file names to see that context.

<details>
<summary>Part II · Theorems 2 and 3, Corollary 1.1 and the finite-parameter conclusion</summary>

The header of `conditional_separation` has implicit variables
`{p : ℕ} {b η κ : ℝ}`. In the other signatures the parameters
appear explicitly. The filter `𝓝[>] 0` means approach through positive
reals. `IsLeast S z` includes membership of `z` in `S`.

**[`OddSpin.Literal.conditional_separation`](lean/odd-spin/OddSpin/ConditionalSeparation.lean#L20)**

```lean
theorem conditional_separation (hp : Odd p) (h₃ : 3 ≤ p) (hb : 0 < b)
    (hη : 0 < η) (hκ : 0 < κ) :
    ∃ cs > (0:ℝ), ∃ ce > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ (m : ℝ) (hm : m ∈ Ioo (0:ℝ) 1), η ≤ m → m ≤ 1-η →
      ∀ X : Literal.Mark, ConditionallySymmetric X →
      η ≤ volume.real (good X.base κ) →
      ∃ Y : Literal.Mark,
        J (Y.one hm) p b a ≤ J (X.one hm) p b a - cs*a^((12:ℝ)-8/p) + ce*a^12 ∧
        unrestricted p b a ≤ J (Y.one hm) p b a ∧
        J (Y.one hm) p b a < J (X.one hm) p b a
```

**[`OddSpin.Literal.conditional_pressure_gap`](lean/odd-spin/OddSpin/MinimizerCost.lean#L46)**

```lean
theorem conditional_pressure_gap (hp : Odd p) (h₃ : 3 ≤ p) (hb : 0 < b)
    (hη : 0 < η) (hκ : 0 < κ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ (m : ℝ) (hm : m ∈ Ioo (0:ℝ) 1), η ≤ m → m ≤ 1-η →
      ∀ X : Literal.Mark, ConditionallySymmetric X → η ≤ volume.real (good X.base κ) →
      ∀ x, HasOneStepLaw x m X → LeastFixed (p-1) (p*b^2) a x →
        Tendsto (Physical.normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 (J (X.one hm) p b a)) ∧
        unrestricted p b a < J (X.one hm) p b a
```

**[`OddSpin.Statement.exact_one_step`](lean/odd-spin/OddSpin/PartTwo.lean#L58)**

```lean
theorem exact_one_step (p : ℕ) (hp : 3 ≤ p) :
    ∃ b m₀ v m X, Literal.ExactPhase p b m₀ v m X
```

**[`OddSpin.Statement.corollary_one_one`](lean/odd-spin/OddSpin/Separation.lean#L19)**

```lean
theorem corollary_one_one (p : ℕ) (hp : Odd p) (h₃ : 3 ≤ p) :
    ∃ b > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      a ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < b^2/a^2 ∧ 0 < Real.artanh a ∧
      ∃ (f m : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (X Y : Literal.Mark) (x : Box forest),
        Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 f) ∧
        Symmetric X ∧ HasOneStepLaw x m X ∧ LeastFixed (p-1) (p*b^2) a x ∧
        Literal.J (X.one hm) p b a = f ∧
        IsLeast (fixedValues p b a) f ∧
        IsLeast (allValues p b a) (⨅ Z : FiniteTrial, Literal.J Z.trial p b a) ∧
        (⨅ Z : FiniteTrial, Literal.J Z.trial p b a) ≤ Literal.J (Y.one hm) p b a ∧
        Literal.J (Y.one hm) p b a < f
```

**[`OddSpin.Statement.strict_at_finite_parameters`](lean/odd-spin/OddSpin/PartTwo.lean#L99)**

```lean
theorem strict_at_finite_parameters (p : ℕ) (hp : Odd p) (h₃ : 3 ≤ p) :
    ∃ b > (0:ℝ), ∃ a ∈ Set.Ioo (0:ℝ) 1, ∃ f : ℝ,
      Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 f) ∧
      Literal.unrestricted p b a < f
```

**[`OddSpin.Literal.strict_counting_bound`](lean/odd-spin/OddSpin/PositiveGap.lean#L49)**

```lean
theorem strict_counting_bound (p : ℕ) (hp : Odd p) (h₃ : 3 ≤ p) :
    ∃ b > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      a ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < b^2/a^2 ∧ 0 < artanh a ∧
      ∃ P : ℝ, Tendsto (counting p (b^2/a^2) (artanh a)) atTop (𝓝 P) ∧
        (⨅ X : PositiveTrial, X.functional p (b^2/a^2) (artanh a)) < P
```

</details>

<details>
<summary>Part II · Actual graph, finite meshes and recursion</summary>

`U` is the unit interval with Lebesgue measure. The alphabet `A` in
`join`, `roll` and `cascade` has a default zero element. The two
averages at a given degree are a finite sum over signs and a nested
log mean over independent groups of uniforms.

**[`OddSpin.OneStep.sign`](lean/odd-spin/OddSpin/Groups.lean#L48)**

```lean
def sign : Bool → ℝ
  | false => 1
  | true => -1
```

**[`OddSpin.Physical.Bond`](lean/odd-spin/OddSpin/PressureBridge.lean#L22)**

```lean
abbrev Bond (p N : ℕ) := Bool × (Fin p → Fin N)
```

**[`OddSpin.Physical.interaction`](lean/odd-spin/OddSpin/PressureBridge.lean#L24)**

```lean
def interaction {p N : ℕ} (e : Bond p N) (s : Fin N → Bool) :=
  sign e.1 * ∏ i, sign (s (e.2 i))
```

**[`OddSpin.Physical.logZ`](lean/odd-spin/OddSpin/PressureBridge.lean#L27)**

```lean
def logZ {p N k : ℕ} (β : ℝ) (E : Fin k → Bond p N) :=
  Real.log (∑ s : Fin N → Bool, Real.exp (β * ∑ i, interaction (E i) s))
```

**[`OddSpin.Physical.expectedLogZ`](lean/odd-spin/OddSpin/PressureBridge.lean#L30)**

```lean
def expectedLogZ (p N k : ℕ) (β : ℝ) :=
  (∑ E : Fin k → Bond p N, logZ β E) / (Fintype.card (Fin k → Bond p N):ℝ)
```

**[`OddSpin.Physical.counting`](lean/odd-spin/OddSpin/PressureBridge.lean#L33)**

```lean
def counting (p : ℕ) (d β : ℝ) (N : ℕ) :=
  (∫ k, expectedLogZ p N k β ∂poissonMeasure (d.toNNReal*N)) / N
```

**[`OddSpin.Physical.shift`](lean/odd-spin/OddSpin/PressureBridge.lean#L36)**

```lean
def shift (d β : ℝ) := Real.log 2 + d * Real.log (Real.cosh β)
```

**[`OddSpin.Physical.normalized`](lean/odd-spin/OddSpin/PressureBridge.lean#L38)**

```lean
def normalized (p : ℕ) (d β : ℝ) (N : ℕ) :=
  counting p d β N - shift d β
```

**[`OddSpin.Literal.U`](lean/odd-spin/OddSpin/UniformMark.lean#L20)**

```lean
abbrev U := ↥unitInterval
```

**[`OddSpin.Literal.Mark`](lean/odd-spin/OddSpin/UniformMark.lean#L22)**

```lean
structure Mark where
  spin : U → U → ℝ
  measurable : Measurable (Function.uncurry spin)
  bound : ∀ w s, |spin w s| ≤ 1
```

**[`OddSpin.Literal.Trial`](lean/odd-spin/OddSpin/UniformMeshes.lean#L23)**

```lean
structure Trial where
  levels : List ℝ
  ordered : (0 :: (levels ++ [1])).Pairwise (· < ·)
  spin : (ℕ → U) → ℝ
  measurable : Measurable spin
  bound : ∀ z, |spin z| ≤ 1
```

**[`OddSpin.Literal.Mark.one`](lean/odd-spin/OddSpin/UniformMeshes.lean#L30)**

```lean
def Mark.one (Y : Literal.Mark) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) : Trial where
  levels := [m]
  ordered := by simp [hm.1,hm.2]
  spin z := Y.spin (z 0) (z 1)
  measurable := Y.measurable.comp (show Measurable (fun z : ℕ → U => (z 0,z 1)) by fun_prop)
  bound _ := Y.bound _ _
```

**[`OddSpin.Literal.FiniteTrial`](lean/odd-spin/OddSpin/FinitePrefix.lean#L19)**

```lean
structure FiniteTrial where
  levels : List ℝ
  ordered : (0 :: (levels ++ [1])).Pairwise (· < ·)
  spin : (Fin (levels.length+1) → U) → ℝ
  measurable : Measurable spin
  bound : ∀ z, |spin z| ≤ 1
```

**[`OddSpin.Literal.FiniteTrial.trial`](lean/odd-spin/OddSpin/FinitePrefix.lean#L31)**

```lean
def FiniteTrial.trial (X : FiniteTrial) : Trial where
  levels := X.levels
  ordered := X.ordered
  spin u := X.spin (takeSeeds _ u)
  measurable := X.measurable.comp (show Measurable (takeSeeds (A:=U) (X.levels.length+1)) from
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val)
  bound _ := X.bound _
```

**[`OddSpin.Literal.join`](lean/odd-spin/OddSpin/UniformMeshes.lean#L39)**

```lean
def join (x : A) (z : ℕ → A) : ℕ → A
  | 0 => x
  | i+1 => z i
```

**[`OddSpin.Literal.roll`](lean/odd-spin/OddSpin/UniformMeshes.lean#L53)**

```lean
def roll (μ : Measure A) : List ℝ → ((ℕ → A) → ℝ) → ℝ
  | [], g => g 0
  | m::ms, g => log (∫ x, exp (m * roll μ ms (fun z => g (join x z))) ∂μ) / m
```

**[`OddSpin.Literal.cascade`](lean/odd-spin/OddSpin/UniformMeshes.lean#L57)**

```lean
def cascade (ms : List ℝ) (μ : Measure A) (g : (ℕ → A) → ℝ) :=
  ∫ u, roll μ ms (fun z => g (join u z)) ∂μ
```

**[`OddSpin.Literal.uniform`](lean/odd-spin/OddSpin/UniformMeshes.lean#L60)**

```lean
def uniform (k : ℕ) := Measure.pi (fun _ : Fin k => (volume : Measure U))
```

**[`OddSpin.Literal.Block`](lean/odd-spin/OddSpin/UniformMeshes.lean#L64)**

```lean
abbrev Block (k : ℕ) := Fin k → U
```

**[`OddSpin.Literal.product`](lean/odd-spin/OddSpin/UniformMeshes.lean#L66)**

```lean
def product (X : Trial) {k : ℕ} (u : ℕ → Block k) :=
  ∏ i, X.spin (fun j => u j i)
```

**[`OddSpin.Literal.valueAt`](lean/odd-spin/OddSpin/SampledSpin.lean#L40)**

```lean
def valueAt (a : ℝ) (x : Fin n → ℝ) :=
  ((∏ i, (1+a*x i)) + ∏ i, (1-a*x i))/2
```

**[`OddSpin.Literal.bond`](lean/odd-spin/OddSpin/UniformMeshes.lean#L69)**

```lean
def bond (X : Trial) (p : ℕ) (a : ℝ) (e : ℝ) :=
  cascade X.levels (uniform p) (fun u => log (1 + e*a*product X u))
```

**[`OddSpin.Literal.siteAt`](lean/odd-spin/OddSpin/UniformMeshes.lean#L72)**

```lean
def siteAt (X : Trial) (k n : ℕ) (a : ℝ) (e : Fin n → Bool) :=
  cascade X.levels (Measure.pi (fun _ : Fin n => uniform k))
    (fun u => log (valueAt a (fun i => sign (e i) * product X (fun j => u j i))))
```

**[`OddSpin.OneStep.fair`](lean/odd-spin/OddSpin/Groups.lean#L58)**

```lean
def fair (k : ℕ) (b : Fin k → Bool) := weight 0 b
```

**[`OddSpin.Literal.degreeValue`](lean/odd-spin/OddSpin/UniformMeshes.lean#L76)**

```lean
def degreeValue (X : Trial) (k : ℕ) (a : ℝ) (n : ℕ) :=
  ∑ e, fair n e * siteAt X k n a e
```

**[`OddSpin.OneStep.rate`](lean/odd-spin/OddSpin/PoissonLoss.lean#L42)**

```lean
def rate (p : ℕ) (b a : ℝ) : ℝ≥0 := ((p:ℝ)*(b^2/a^2)).toNNReal
```

**[`OddSpin.Literal.J`](lean/odd-spin/OddSpin/UniformMeshes.lean#L79)**

```lean
def J (X : Trial) (p : ℕ) (b a : ℝ) :=
  (∫ n, degreeValue X (p-1) a n ∂poissonMeasure (rate p b a)) -
    b^2/a^2*((p:ℝ)-1) * ((bond X p a 1 + bond X p a (-1))/2)
```

**[`OddSpin.Literal.unrestricted`](lean/odd-spin/OddSpin/UniformMeshes.lean#L83)**

```lean
def unrestricted (p : ℕ) (b a : ℝ) := ⨅ X : Trial, J X p b a
```

**[`OddSpin.Literal.PositiveTrial`](lean/odd-spin/OddSpin/PositiveLevels.lean#L61)**

```lean
structure PositiveTrial where
  levels : List ℝ
  nonempty : levels ≠ []
  ordered : (0 :: (levels ++ [1])).Pairwise (· < ·)
  spin : (Fin levels.length → U) → ℝ
  measurable : Measurable spin
  bound : ∀ z, |spin z| ≤ 1
```

**[`OddSpin.Literal.PositiveTrial.functional`](lean/odd-spin/OddSpin/CountingMesh.lean#L65)**

```lean
def functional (X : PositiveTrial) (p : ℕ) (d β : ℝ) :=
  log 2 + (∫ n, X.site (p-1) β n ∂poissonMeasure ((p:ℝ)*d).toNNReal) -
    (∫ n, X.edges p β n ∂poissonMeasure ((↑(p-1:ℕ):ℝ)*d).toNNReal)
```

**[`OddSpin.Literal.positive_identity`](lean/odd-spin/OddSpin/PositiveGap.lean#L21)**

```lean
theorem positive_identity {p : ℕ} (hp : 1 ≤ p) (b : ℝ) {a β : ℝ}
    (ha : Tiny a) (hβ : tanh β = a) :
    (⨅ X : PositiveTrial, X.functional p (b^2/a^2) β) =
      Physical.shift (b^2/a^2) β + Literal.unrestricted p b a
```

</details>

<details>
<summary>Part II · The uniformity test, exact phase and two minima</summary>

`x` denotes the compact array. At a given root, `mom` is the
conditional even moment. The term `good` in the first theorem tests
the smallest eigenvalue of the Gram matrix at that root. The final
definitions show what the pressure and the competitor are compared with.

**[`OddSpin.Literal.ConditionallySymmetric`](lean/odd-spin/OddSpin/ConditionalLaw.lean#L17)**

```lean
def ConditionallySymmetric (X : Literal.Mark) :=
  ∀ᵐ w : U, ∀ g : ℝ → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |x| ≤ 1 → |g x| ≤ C) →
    (∫ s, g (X.spin w s)) = ∫ s, g (-X.spin w s)
```

**[`OddSpin.Literal.Symmetric`](lean/odd-spin/OddSpin/UniformSeparation.lean#L22)**

```lean
def Symmetric (Y : Literal.Mark) :=
  ∀ (u : U) (g : ℝ → ℝ), Measurable g → (∃ C : ℝ, ∀ x, |x| ≤ 1 → |g x| ≤ C) →
    (∫ s, g (Y.spin u s)) = ∫ s, g (-Y.spin u s)
```

**[`OddSpin.OneStep.mom`](lean/odd-spin/OddSpin/RootLaw.lean#L67)**

```lean
def mom (j : ℕ) (w : Ω) := ∫ s, (X.spin w s)^(2*j) ∂X.inner
```

**[`OddSpin.OneStep.energy`](lean/odd-spin/OddSpin/RootLaw.lean#L86)**

```lean
def energy (v : Vec) := ∑ i, v i ^ 2
```

**[`OddSpin.OneStep.form`](lean/odd-spin/OddSpin/RootLaw.lean#L87)**

```lean
def form (A : Mat) (v : Vec) := ∑ i, v i * (Matrix.of A *ᵥ v) i
```

**[`OddSpin.OneStep.strong`](lean/odd-spin/OddSpin/RootLaw.lean#L88)**

```lean
def strong (κ : ℝ) (A : Mat) := ∀ v, κ * energy v ≤ form A v
```

**[`OddSpin.OneStep.gram`](lean/odd-spin/OddSpin/RootLaw.lean#L89)**

```lean
def gram (w : Ω) : Mat := fun i j => mom X (i.val+j.val+1) w
```

**[`OddSpin.OneStep.good`](lean/odd-spin/OddSpin/RootLaw.lean#L90)**

```lean
def good (κ : ℝ) : Set Ω := {w | strong κ (gram X w)}
```

**[`OddSpin.OneStep.normal`](lean/odd-spin/OddSpin/TiltedNormal.lean#L21)**

```lean
def normal (v : ℝ) := gaussianReal 0 v.toNNReal
```

**[`OddSpin.OneStep.tiltWeight`](lean/odd-spin/OddSpin/TiltedNormal.lean#L27)**

```lean
def tiltWeight (m x : ℝ) := (Real.cosh x)^m
```

**[`OddSpin.OneStep.Z`](lean/odd-spin/OddSpin/TiltedNormal.lean#L28)**

```lean
def Z (m v : ℝ) := ∫ x, tiltWeight m x ∂normal v
```

**[`OddSpin.OneStep.gaussianMoment`](lean/odd-spin/OddSpin/TiltedNormal.lean#L30)**

```lean
def gaussianMoment (m v : ℝ) (j : ℕ) :=
  (∫ x, tiltWeight m x * (Real.tanh x)^(2*j) ∂normal v) / Z m v
```

**[`OddSpin.OneStep.error`](lean/odd-spin/OddSpin/GramMargin.lean#L91)**

```lean
def error (X : Base Ω S) (l : ℕ → ℝ) (j : ℕ) :=
  ∫ w, (mom X j w - l j)^2 ∂X.outer
```

**[`OddSpin.Literal.HasOneStepLaw`](lean/odd-spin/OddSpin/SampleMoments.lean#L20)**

```lean
def HasOneStepLaw (x : Moment.Box forest) (m : ℝ) (X : Literal.Mark) :=
  ∀ i, ∀ᵐ T ∂law (degree i), Tree.raw x (degree i) T =
    ∫ u, ∏ A ∈ parts T m (Finset.range (degree i)), childMoment X u A.card
```

**[`OddSpin.Layer.Tiny`](lean/odd-spin/OddSpin/ResponseSeries.lean#L17)**

```lean
def Tiny (a : ℝ) := a ∈ Ioc (0:ℝ) (1/256)
```

**[`OddSpin.Layer.domain`](lean/odd-spin/OddSpin/TreeCompact.lean#L65)**

```lean
def domain : Set (Box forest) :=
  {x | Cube x ∧ Heat.CDF (pair x) ∧ ∃ u : ℕ → Record, Approaches (fun n => (u n).box) x}
```

**[`OddSpin.Moment.Same`](lean/odd-spin/OddSpin/MomentSpace.lean#L40)**

```lean
def Same (x y : Box H) := ∀ i, x i =ᵐ[(axis H i).law] y i
```

**[`OddSpin.Moment.game`](lean/odd-spin/OddSpin/WeakGame.lean#L17)**

```lean
def game (k : ℕ) (c a : ℝ) (S : Box H → ℝ) (x y : Box H) :=
  S y + c/2 * dot a x y - c/(2*(k+1)) * dot a x (x^k)
```

**[`OddSpin.Layer.LeastFixed`](lean/odd-spin/OddSpin/PhaseReal.lean#L35)**

```lean
def LeastFixed (k : ℕ) (c a : ℝ) (x : Box forest) :=
  x ∈ domain ∧ Same (R c a (x^k)) x ∧
    ∀ y ∈ domain, Same (R c a (y^k)) y →
      game k c a (S c a) x (x^k) ≤ game k c a (S c a) y (y^k)
```

**[`OddSpin.Literal.ExactPhase`](lean/odd-spin/OddSpin/UniformPhase.lean#L17)**

```lean
structure ExactPhase (p : ℕ) (b m₀ v : ℝ) (m : ℝ → ℝ) (X : ℝ → Literal.Mark) : Prop where
  strength : 0 < b
  interior : m₀ ∈ Ioo (0:ℝ) 1
  positive : 0 < v
  exponent : Tendsto m (𝓝[>] 0) (𝓝 m₀)
  exact : ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ (hm : m a ∈ Ioo (0:ℝ) 1) (x : Box forest),
    Symmetric (X a) ∧ HasOneStepLaw x (m a) (X a) ∧
    LeastFixed (p-1) (p*b^2) a x ∧
    game (p-1) (p*b^2) a (S (p*b^2) a) x (x^(p-1)) = J ((X a).one hm) p b a ∧
    Tendsto (Physical.normalized p (b^2/a^2) (Real.artanh a)) atTop
      (𝓝 (J ((X a).one hm) p b a))
  moments : ∀ j, 1 ≤ j → Tendsto (fun a =>
    OneStep.error (X a).base (gaussianMoment m₀ v) j) (𝓝[>] (0:ℝ)) (𝓝 0)
```

**[`OddSpin.Statement.fixedValues`](lean/odd-spin/OddSpin/SelectedPressure.lean#L18)**

```lean
def fixedValues (p : ℕ) (b a : ℝ) : Set ℝ :=
  {j | ∃ x ∈ domain, Same (R (p*b^2) a (x^(p-1))) x ∧
    game (p-1) (p*b^2) a (S (p*b^2) a) x (x^(p-1)) = j}
```

**[`OddSpin.Statement.allValues`](lean/odd-spin/OddSpin/BothMinima.lean#L20)**

```lean
def allValues (p : ℕ) (b a : ℝ) : Set ℝ :=
  {j | ∃ x ∈ domain, game (p-1) (p*b^2) a (S (p*b^2) a) x (x^(p-1)) = j}
```

**[`OddSpin.Statement.pressure_is_least`](lean/odd-spin/OddSpin/SelectedPressure.lean#L22)**

```lean
theorem pressure_is_least (p : ℕ) (hp : 2 ≤ p) {b a : ℝ} (hb : 0 < b) (ha : Tiny a) :
    ∃ f : ℝ, Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 f) ∧
      IsLeast (fixedValues p b a) f
```

</details>

<details>
<summary>Eight pressure, insertion and optimization declarations</summary>

In the table statements `{κ : Type} [Fintype κ] [Nonempty κ]`
is the finite label space. In `stationary_formula` and `max_csp`
the ambient parameters include `{p : ℕ} {d : ℝ≥0} {F : Table κ p}`.
In `max_three_sat` the density `{d : ℝ≥0}` is implicit. Each name below
is fully qualified. The symbol `𝓝` denotes the neighborhood filter.

**`OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.poisson_formula`**  
[SignedFormula.lean, line 25](lean/finite-game/SignedFormula.lean#L25)

```lean
theorem poisson_formula {p : ℕ} {d : ℝ≥0} {F : Table κ p}
    (hd : 0 < d) (hs : Bulk.Symmetric F) (hr : Reversible F) :
    Tendsto (upperValue d F) atTop (𝓝 (gameValue d F)) ∧
    Tendsto (fun n => poissonGraph d F n/n) atTop (𝓝 (gameValue d F))
```

**`OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.signed_formula`**  
[SignedFormula.lean, line 34](lean/finite-game/SignedFormula.lean#L34)

```lean
theorem signed_formula (p : ℕ) {d : ℝ≥0} (hd : 0 < d) (β : ℝ) :
    let F := signedTable p β
    Tendsto (upperValue d F) atTop (𝓝 (gameValue d F)) ∧
    Tendsto (fun n => poissonGraph d F n/n) atTop (𝓝 (gameValue d F))
```

**`OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.literal_formula`**  
[Unshuffle.lean, line 64](lean/finite-game/Unshuffle.lean#L64)

```lean
theorem literal_formula (F : Table κ p) {d : ℝ≥0} (hd : 0 < d) :
    let T := trialTable F
    Tendsto (upperValue d T) atTop (𝓝 (gameValue d T)) ∧
    IsLeast (Stationary.values d T) (gameValue d T) ∧
    Tendsto (fun n => poissonGraph d (signed F) n / n) atTop (𝓝 (gameValue d T))
```

**`OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Stationary.stationary_formula`**  
[StationaryFormula.lean, line 61](lean/finite-game/StationaryFormula.lean#L61)

```lean
theorem stationary_formula (hd : 0 < d) (hs : Bulk.Symmetric F) (hr : Reversible F) :
    IsLeast (values d F) (gameValue d F)
```

**`OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.signed_XOR`**  
[MaxXOR.lean, line 26](lean/finite-game/MaxXOR.lean#L26)

```lean
theorem signed_XOR (p : ℕ) {d : ℝ≥0} (hd : 0 < d) (fixed : Bool) :
    Tendsto (fun n => error fixed d n (bondLaw n p) (fun xs => (maxXOR xs:ℝ))
      (satValue p d)) atTop (𝓝 0)
```

**`OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.max_csp`**  
[Optimum.lean, line 75](lean/finite-game/Optimum.lean#L75)

```lean
theorem max_csp (h : Admissible F) (hd : 0 < d) (fixed : Bool) :
    Tendsto (fun n => Ground.error fixed d n (Counts.bondLaw n p)
      (opt F) (solution F d)) atTop (𝓝 0)
```

**`OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.max_three_sat`**  
[Predicates.lean, line 83](lean/finite-game/Predicates.lean#L83)

```lean
theorem max_three_sat (hd : 0 < d) :
    let T := disjunction 2
    Tendsto (fun n => sampling (Ground.distinctLaw n 2) ⌊(d:ℝ)*n⌋₊
      (fun xs => |(maxCount T xs:ℝ) - n*solution (score T) d|) / n) atTop (𝓝 0)
```

**`OAI.DilutedSpinGlass.UniversalDictionary.Flexible.prescribed_trees`**  
[Prescribed.lean, line 1626](lean/finite-game/Prescribed.lean#L1626)

```lean
theorem prescribed_trees (M : Family)
    (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Spec L×ℕ → ℝ)
    (he : ∀ L j, Tendsto (fun n => deviation (weights L) prior (gridExponents L) direction anchor
      M j (Ns L n+1) (us L n)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun L => limsup (fun n => qExpect (grid (L+1) 0 (L+1))
      (physicalShapeDeviation M (Ns L n+1) L (us L n)) k (single (L+1))) atTop)
      atTop (𝓝 0)
```

</details>

<details>
<summary>Auxiliary perturbation and cubic estimates · the original 18 Twist roots</summary>

The declarations are in `OddSpin.Twist`, including the three in
`Cubic.lean`. In `signed_site`, Ω is a measurable space with probability
measure μ. In `integrated_separation` the ambient parameters are

```lean
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
```

**`OddSpin.Twist.cancel_13`**  
[Twist.lean, line 46](lean/odd-spin/OddSpin/Twist.lean#L46)

```lean
theorem cancel_13 {p : ℕ} (hp : Odd p) {a m u : ℝ} (ha : 0 < a)
    (hm : 0 < m) (hm' : m < 1) :
    m*a*(first p m u a)^p + third m*a^3*(-u)^p = 0
```

**`OddSpin.Twist.residual_135`**  
[Twist.lean, line 55](lean/odd-spin/OddSpin/Twist.lean#L55)

```lean
theorem residual_135 {p : ℕ} (hp : Odd p) {a m u : ℝ} (ha : 0 < a)
    (hm : 0 < m) (hm' : m < 1) (b₅ T : ℝ) :
    m*a*(first p m u a)^p + third m*a^3*(-u)^p + b₅*a^5*(0:ℝ)^p + T = T
```

**`OddSpin.Twist.mixed_coeff`**  
[Twist.lean, line 62](lean/odd-spin/OddSpin/Twist.lean#L62)

```lean
theorem mixed_coeff {m z : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) (hz : |z| ≤ 1) :
    m^2 ≤ m*(1+(m-1)*z^2)
```

**`OddSpin.Twist.mixed_scale`**  
[Twist.lean, line 70](lean/odd-spin/OddSpin/Twist.lean#L70)

```lean
theorem mixed_scale {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a) (m u : ℝ) :
    a^2 * first p m u a ^ (2*(p-1)) =
      (u * scale p m)^(2*(p-1)) * a ^ ((6:ℝ)-4/p)
```

**`OddSpin.Twist.edge_identity`**  
[Twist.lean, line 99](lean/odd-spin/OddSpin/Twist.lean#L99)

```lean
theorem edge_identity {m I D : ℝ} (hl : 0 < I+D) (hr : 0 < I-D) :
    (Real.log I - (Real.log (I+D) + Real.log (I-D))/2)/m = edgeGap m I D
```

**`OddSpin.Twist.edge_bound`**  
[Twist.lean, line 116](lean/odd-spin/OddSpin/Twist.lean#L116)

```lean
theorem edge_bound {m I D a : ℝ} (hm : 1/2 ≤ m) (hI : 1/2 ≤ I)
    (ha : 0 < a) (ha' : a ≤ 1/8) (hD : |D| ≤ 2*a^7) :
    0 ≤ edgeGap m I D ∧ edgeGap m I D ≤ 32*a^14
```

**`OddSpin.Twist.fourGap_lower`**  
[SignGap.lean, line 36](lean/odd-spin/OddSpin/SignGap.lean#L36)

```lean
theorem fourGap_lower {A B C D : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (hu : A+B+C+D ≤ 16) :
    (cross A B C D)^2/32 ≤ fourGap A B C D
```

**`OddSpin.Twist.integrated_separation`**  
[Average.lean, line 71](lean/odd-spin/OddSpin/Average.lean#L71)

```lean
theorem integrated_separation {p : ℕ} (hp : 1 ≤ p) {a b k K δ m S S' H H' : ℝ}
    {I D : Ξ → ℝ} {g : Ω → ℝ} {U : Set Ω}
    (hU : MeasurableSet U) (hδ : δ ≤ μ.real U) (hk : 0 ≤ k)
    (hm : 1/2 ≤ m) (ha : 0 < a) (ha' : a ≤ 1/8)
    (hsmall : 2*K*a^((2:ℝ)/p) ≤ k)
    (hsmall' : 32*b^2*((p:ℝ)-1)*a^((8:ℝ)/p) < δ*(k^2/128))
    (hsite : S-S' = ∫ x, g x ∂μ) (hgi : Integrable g μ)
    (hgn : ∀ x, 0 ≤ g x) (hdata : ∀ x ∈ U, SiteData p a k K (g x))
    (hedge : H'-H = ∫ y, edgeGap m (I y) (D y) ∂ν)
    (hI : ∀ y, 1/2 ≤ I y) (hD : ∀ y, |D y| ≤ 2*a^7) :
    S' + (b^2/a^2)*((p:ℝ)-1)*H' < S + (b^2/a^2)*((p:ℝ)-1)*H
```

**`OddSpin.Twist.uniform_threshold`**  
[Uniform.lean, line 52](lean/odd-spin/OddSpin/Uniform.lean#L52)

```lean
theorem uniform_threshold {p : ℕ} (hp : 1 ≤ p) {u M δ : ℝ}
    (hu : 0 < u) (hM : M < 1) (hδ : 0 < δ) (b : ℝ) :
    ∃ a₀ > (0:ℝ), ∀ a ∈ Set.Ioo (0:ℝ) a₀, a ≤ 1/8 ∧
    2*1546*a^((2:ℝ)/p) ≤ common p u M ∧
    32*b^2*((p:ℝ)-1)*a^((8:ℝ)/p) < δ*((common p u M)^2/128)
```

**`OddSpin.Twist.common_loss`**  
[Uniform.lean, line 73](lean/odd-spin/OddSpin/Uniform.lean#L73)

```lean
theorem common_loss {p : ℕ} (hp : 1 ≤ p) {a k A B C D : ℝ}
    (ha : 0 < a) (hk : 0 ≤ k)
    (hs : 2*1546 * a^((2:ℝ)/p) ≤ k)
    (hl : k * a^((6:ℝ)-4/p) - 1546 * a^((6:ℝ)-2/p) ≤ |cross A B C D|)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hu : A+B+C+D ≤ 16) :
    k^2 / 128 * a^((12:ℝ)-8/p) ≤ fourGap A B C D
```

**`OddSpin.Twist.signed_average`**  
[Uniform.lean, line 40](lean/odd-spin/OddSpin/Uniform.lean#L40)

```lean
theorem signed_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {a m u M : ℝ} {p : ℕ}
    (hu : 0 < u) (hm : 1/2 ≤ m) (hmM : m ≤ M) (hM : M < 1)
    (ha : 0 < a) (hi : Integrable f μ)
    (hf : ∀ i, mainConstant p m u * a^((6:ℝ)-4/p) - 1546*a^((6:ℝ)-2/p) ≤ f i) :
    common p u M * a^((6:ℝ)-4/p) - 1546*a^((6:ℝ)-2/p) ≤ ∫ i, f i ∂μ
```

**`OddSpin.Twist.group_moment`**  
[Moments.lean, line 19](lean/odd-spin/OddSpin/Moments.lean#L19)

```lean
theorem group_moment {p : ℕ} (μ : Fin p → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Fin p → ℝ → ℝ) (j : ℕ) {τ : ℝ} (ht : ∀ i, (∫ x, l i x * x^j ∂μ i) = τ) :
    (∫ x : Fin p → ℝ, (∏ i, l i (x i)) * (∏ i, x i)^j ∂Measure.pi μ) = τ^p
```

**`OddSpin.Twist.edge_expectation`**  
[Moments.lean, line 59](lean/odd-spin/OddSpin/Moments.lean#L59)

```lean
theorem edge_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} (hp : Odd p) {m u a : ℝ}
    (hm : 0 < m) (hm' : m < 1) (ha : 0 < a) (ha' : a ≤ 1/2)
    {g x : Ω → ℝ} (hg : Measurable g) (hx : Measurable x)
    (hg' : ∀ i, |g i| ≤ 1) (hx' : ∀ i, |x i| ≤ 1)
    (h₁ : (∫ i, g i * x i^1 ∂μ) = (first p m u a)^p)
    (h₃ : (∫ i, g i * x i^3 ∂μ) = (-u)^p)
    (h₅ : (∫ i, g i * x i^5 ∂μ) = 0)
    (hi : Integrable (fun i => g i * oddP m (a*x i)) μ) :
    |∫ i, g i * oddP m (a*x i) ∂μ| ≤ 2*a^7
```

**`OddSpin.Twist.signed_site`**  
[SiteEstimate.lean, line 77](lean/odd-spin/OddSpin/SiteEstimate.lean#L77)

```lean
theorem signed_site {p : ℕ} (hp : 1 ≤ p) {m u a z : ℝ}
    (hm : 0 < m) (hm' : m < 1) (hu : 0 < u) (hu' : u ≤ 1)
    (ha : 0 < a) (ha' : a ≤ 1/8) (hz : |z| ≤ 1)
    {g x y : Ω → ℝ} (hg : ∀ i, |g i| ≤ 1) (hx : ∀ i, |x i| ≤ a) (hy : ∀ i, |y i| ≤ a)
    (hi : Integrable (fun i => g i * projected m z (x i) (y i)) μ)
    (h₂ : Integrable (fun i => g i * (x i*y i)) μ)
    (h₄ : Integrable (fun i => g i * (x i^3*y i + x i*y i^3)) μ)
    (he₂ : (∫ i, g i * (x i*y i) ∂μ) = a^2 * first p m u a^(2*(p-1)))
    (he₄ : (∫ i, g i * (x i^3*y i + x i*y i^3) ∂μ) =
      2*a^4 * (first p m u a*(-u))^(p-1)) :
    mainConstant p m u * a^((6:ℝ)-4/p) - 1546*a^((6:ℝ)-2/p) ≤
      ∫ i, g i * projected m z (x i) (y i) ∂μ
```

**`OddSpin.Twist.projected_bound`**  
[Bivariate.lean, line 118](lean/odd-spin/OddSpin/Bivariate.lean#L118)

```lean
theorem projected_bound {z x y a m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hz : |z| ≤ 1) (hx : |x| ≤ a) (hy : |y| ≤ a) (ha : a ≤ 1/8) :
    |projected m z x y - lowPoly m z x y| ≤ 1532*a^6
```

**`OddSpin.Twist.cubic_constant`**  
[Cubic.lean, line 31](lean/odd-spin/OddSpin/Cubic.lean#L31)

```lean
theorem cubic_constant {m : ℝ} (hm : 1/2 ≤ m)
    (hm' : m ≤ 1 - 5/(10:ℝ)^8) :
    1/(10:ℝ)^93 ≤ mainConstant 3 m (1/(10:ℝ)^20)
```

**`OddSpin.Twist.cubic_site`**  
[Cubic.lean, line 57](lean/odd-spin/OddSpin/Cubic.lean#L57)

```lean
theorem cubic_site {a A B C D : ℝ} (ha : 0 < a) (hc : a ≤ 1/(10:ℝ)^1024)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hu : A+B+C+D ≤ 16)
    (hl : (1/(10:ℝ)^93)*a^((14:ℝ)/3) - 1546*a^((16:ℝ)/3) ≤ |cross A B C D|) :
    2/(10:ℝ)^190 * a^((28:ℝ)/3) ≤ fourGap A B C D
```

**`OddSpin.Twist.cubic_separation`**  
[Cubic.lean, line 70](lean/odd-spin/OddSpin/Cubic.lean#L70)

```lean
theorem cubic_separation {a S S' H H' : ℝ}
    (ha : 0 < a) (hc : a ≤ 1/(10:ℝ)^1024)
    (he : H'-H ≤ 32*a^14)
    (hs : 1/(10:ℝ)^190 * a^((28:ℝ)/3) ≤ S-S') :
    S' + (1.085544^2/a^2)*2*H' + 1/(10:ℝ)^191 * a^((28:ℝ)/3) ≤
      S + (1.085544^2/a^2)*2*H
```

</details>

<details>
<summary>Additional definitions and helper statements in Twist.lean and Cubic.lean</summary>

This block completes the public declarations of the two modules.
These definitions and helpers are separate from the list of exported roots.

**`OddSpin.Twist.third`**  
[Twist.lean, line 23](lean/odd-spin/OddSpin/Twist.lean#L23)

```lean
def third (m : ℝ) : ℝ := m * (m-1) * (m-2) / 6
```

**`OddSpin.Twist.scale`**  
[Twist.lean, line 25](lean/odd-spin/OddSpin/Twist.lean#L25)

```lean
def scale (p : ℕ) (m : ℝ) : ℝ := (third m / m) ^ ((p:ℝ)⁻¹)
```

**`OddSpin.Twist.first`**  
[Twist.lean, line 27](lean/odd-spin/OddSpin/Twist.lean#L27)

```lean
def first (p : ℕ) (m u a : ℝ) : ℝ :=
  u * scale p m * a ^ ((2:ℝ) / p)
```

**`OddSpin.Twist.third_pos`**  
[Twist.lean, line 30](lean/odd-spin/OddSpin/Twist.lean#L30)

```lean
theorem third_pos {m : ℝ} (hm : 0 < m) (hm' : m < 1) : 0 < third m
```

**`OddSpin.Twist.first_pow`**  
[Twist.lean, line 36](lean/odd-spin/OddSpin/Twist.lean#L36)

```lean
theorem first_pow {p : ℕ} (hp : 0 < p) {m u a : ℝ} (hm : 0 < m)
    (hm' : m < 1) (ha : 0 < a) :
    (first p m u a)^p = u^p * (third m / m) * a^2
```

**`OddSpin.Twist.edgeGap`**  
[Twist.lean, line 84](lean/odd-spin/OddSpin/Twist.lean#L84)

```lean
def edgeGap (m I D : ℝ) : ℝ :=
  -(Real.log (1-D^2/I^2))/(2*m)
```

**`OddSpin.Twist.log_pair_identity`**  
[Twist.lean, line 87](lean/odd-spin/OddSpin/Twist.lean#L87)

```lean
theorem log_pair_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log ((x+y)/2) - (Real.log x + Real.log y)/2 =
      -Real.log (1-((x-y)/2)^2/((x+y)/2)^2)/2
```

**`OddSpin.Twist.logDeficit`**  
[Twist.lean, line 106](lean/odd-spin/OddSpin/Twist.lean#L106)

```lean
theorem logDeficit {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1/2) :
    s ≤ -Real.log (1-s) ∧ -Real.log (1-s) ≤ 2*s
```

**`OddSpin.Twist.cubic_scale`**  
[Cubic.lean, line 18](lean/odd-spin/OddSpin/Cubic.lean#L18)

```lean
theorem cubic_scale {m : ℝ} (hm : 1/2 ≤ m)
    (hm' : m ≤ 1 - 5/(10:ℝ)^8) :
    1/(10:ℝ)^3 ≤ scale 3 m
```

**`OddSpin.Twist.relax`**  
[Cubic.lean, line 41](lean/odd-spin/OddSpin/Cubic.lean#L41)

```lean
theorem relax {a : ℝ} (hc : a ≤ 1/(10:ℝ)^1024) : a ≤ 1/(10:ℝ)^200
```

**`OddSpin.Twist.cubic_small`**  
[Cubic.lean, line 45](lean/odd-spin/OddSpin/Cubic.lean#L45)

```lean
theorem cubic_small {a : ℝ} (ha : 0 < a) (hc : a ≤ 1/(10:ℝ)^1024) :
    2*1546 * a^((2:ℝ)/(3:ℕ)) ≤ 1/(10:ℝ)^93
```

</details>

<details>
<summary>Full index of the 96 finite-game roots and 374 OddSpin roots</summary>

The order follows the two `Audit.lean` files. The OddSpin audit also includes
results on other models. A root appearing in this index does not by itself
indicate a use in this article.

**finite-game**

The prefix `OAI.DilutedSpinGlass.UniversalDictionary.Flexible.` is suppressed except for the two `OddLower` names, which are given in full.

| Root | Source |
| --- | --- |
| `prescribed_trees` | [Prescribed.lean L1626](lean/finite-game/Prescribed.lean#L1626) |
| `exists_maximum` | [ContactTheorem.lean L22](lean/finite-game/ContactTheorem.lean#L22) |
| `all_trees` | [ContactTheorem.lean L60](lean/finite-game/ContactTheorem.lean#L60) |
| `insertion_at_penalized_maxima` | [ContactTheorem.lean L70](lean/finite-game/ContactTheorem.lean#L70) |
| `reservoir_insertion` | [ContactRobust.lean L92](lean/finite-game/ContactRobust.lean#L92) |
| `close_pressures` | [ContactSlack.lean L22](lean/finite-game/ContactSlack.lean#L22) |
| `robust_error` | [ContactRobust.lean L29](lean/finite-game/ContactRobust.lean#L29) |
| `penalty_bound` | [ContactFee.lean L74](lean/finite-game/ContactFee.lean#L74) |
| `contact_coordinate` | [ContactTheorem.lean L27](lean/finite-game/ContactTheorem.lean#L27) |
| `selectedCount_mean` | [ContactCounts.lean L62](lean/finite-game/ContactCounts.lean#L62) |
| `pressure_slope` | [ContactSlope.lean L81](lean/finite-game/ContactSlope.lean#L81) |
| `fluctuation` | [ContactVariation.lean L30](lean/finite-game/ContactVariation.lean#L30) |
| `pressure_continuous` | [ContactPressure.lean L72](lean/finite-game/ContactPressure.lean#L72) |
| `insertionLog_of_errors` | [ContactInsertion.lean L126](lean/finite-game/ContactInsertion.lean#L126) |
| `OddLower.signed_lower` | [OddLower.lean L62](lean/finite-game/OddLower.lean#L62) |
| `OddLower.cubic_lower` | [OddLower.lean L70](lean/finite-game/OddLower.lean#L70) |
| `Replacement.best_direction` | [Secant.lean L85](lean/finite-game/Secant.lean#L85) |
| `Replacement.uniform_move` | [UniformMove.lean L42](lean/finite-game/UniformMove.lean#L42) |
| `Replacement.select` | [FrameField.lean L76](lean/finite-game/FrameField.lean#L76) |
| `Replacement.replace_one` | [OneMove.lean L42](lean/finite-game/OneMove.lean#L42) |
| `Replacement.replace_all` | [Trajectory.lean L47](lean/finite-game/Trajectory.lean#L47) |
| `Replacement.finite_upper` | [PhysicalBoard.lean L89](lean/finite-game/PhysicalBoard.lean#L89) |
| `Replacement.terminal_endpoint` | [Thin.lean L83](lean/finite-game/Thin.lean#L83) |
| `Replacement.Counts.poisson_site` | [Coupling.lean L53](lean/finite-game/Coupling.lean#L53) |
| `Replacement.finite_game` | [Reference.lean L19](lean/finite-game/Reference.lean#L19) |
| `Replacement.finite_poisson_game` | [PoissonGraph.lean L50](lean/finite-game/PoissonGraph.lean#L50) |
| `Replacement.poisson_upper` | [PoissonUpper.lean L29](lean/finite-game/PoissonUpper.lean#L29) |
| `Replacement.signed_identity` | [Bridge.lean L41](lean/finite-game/Bridge.lean#L41) |
| `Replacement.signed_upper` | [Upper.lean L39](lean/finite-game/Upper.lean#L39) |
| `Replacement.cubic_upper` | [Upper.lean L70](lean/finite-game/Upper.lean#L70) |
| `Replacement.Fusion.fairGram` | [FairGram.lean L65](lean/finite-game/FairGram.lean#L65) |
| `Replacement.Fusion.site_tangent` | [FirstVariation.lean L51](lean/finite-game/FirstVariation.lean#L51) |
| `Replacement.Fusion.signed_reversible` | [Stationary.lean L32](lean/finite-game/Stationary.lean#L32) |
| `Replacement.Fusion.stationary_upper` | [Stationary.lean L62](lean/finite-game/Stationary.lean#L62) |
| `Replacement.Cavity.reference_edge` | [Source.lean L76](lean/finite-game/Source.lean#L76) |
| `Replacement.Cavity.expand_cost` | [Arm.lean L51](lean/finite-game/Arm.lean#L51) |
| `Replacement.Cavity.new_marginal` | [Response.lean L63](lean/finite-game/Response.lean#L63) |
| `Replacement.Cavity.finite_comparison` | [Compare.lean L39](lean/finite-game/Compare.lean#L39) |
| `Replacement.Cavity.predict_star` | [StarQuestion.lean L51](lean/finite-game/StarQuestion.lean#L51) |
| `Replacement.Cavity.predict_old` | [OldTest.lean L61](lean/finite-game/OldTest.lean#L61) |
| `Replacement.Cavity.predict_bonds` | [PredictExtra.lean L50](lean/finite-game/PredictExtra.lean#L50) |
| `Replacement.Cavity.fit_from_scatter` | [ApproxAll.lean L38](lean/finite-game/ApproxAll.lean#L38) |
| `Replacement.Cavity.physical_approximation` | [ApproxLimit.lean L56](lean/finite-game/ApproxLimit.lean#L56) |
| `Replacement.Cavity.test_criterion` | [TestCriterion.lean L61](lean/finite-game/TestCriterion.lean#L61) |
| `Replacement.Cavity.cavity_criterion` | [CavityCriterion.lean L25](lean/finite-game/CavityCriterion.lean#L25) |
| `Replacement.Bulk.combined_fresh` | [LiftClause.lean L25](lean/finite-game/LiftClause.lean#L25) |
| `Replacement.Bulk.combined_old` | [LiftClause.lean L37](lean/finite-game/LiftClause.lean#L37) |
| `Replacement.Bulk.new_approx` | [FixedCounts.lean L33](lean/finite-game/FixedCounts.lean#L33) |
| `Replacement.Bulk.old_approx` | [FixedCounts.lean L41](lean/finite-game/FixedCounts.lean#L41) |
| `Replacement.Bulk.gain_row` | [LocalSwap.lean L67](lean/finite-game/LocalSwap.lean#L67) |
| `Replacement.Bulk.step_bound` | [BulkStep.lean L44](lean/finite-game/BulkStep.lean#L44) |
| `Replacement.Bulk.exchange_bound` | [BulkSwap.lean L24](lean/finite-game/BulkSwap.lean#L24) |
| `Replacement.Bulk.scatter_eq` | [PhysicalScatter.lean L24](lean/finite-game/PhysicalScatter.lean#L24) |
| `Replacement.Bulk.result_weighted` | [ReadCost.lean L48](lean/finite-game/ReadCost.lean#L48) |
| `Replacement.Bulk.increment` | [ReadBounds.lean L36](lean/finite-game/ReadBounds.lean#L36) |
| `Replacement.Bulk.exchange` | [ReadBounds.lean L27](lean/finite-game/ReadBounds.lean#L27) |
| `Replacement.Bulk.graph_limit` | [ReservoirBound.lean L63](lean/finite-game/ReservoirBound.lean#L63) |
| `Replacement.Bulk.value_limit` | [ReservoirBound.lean L52](lean/finite-game/ReservoirBound.lean#L52) |
| `Replacement.poisson_formula` | [SignedFormula.lean L25](lean/finite-game/SignedFormula.lean#L25) |
| `Replacement.signed_formula` | [SignedFormula.lean L34](lean/finite-game/SignedFormula.lean#L34) |
| `Replacement.counting_formula` | [SignedFormula.lean L42](lean/finite-game/SignedFormula.lean#L42) |
| `Replacement.cubic_formula` | [SignedFormula.lean L49](lean/finite-game/SignedFormula.lean#L49) |
| `Replacement.Stationary.near_mp` | [StationaryLimit.lean L47](lean/finite-game/StationaryLimit.lean#L47) |
| `Replacement.Stationary.stationary_formula` | [StationaryFormula.lean L61](lean/finite-game/StationaryFormula.lean#L61) |
| `Replacement.Stationary.signed_stationary` | [StationaryFormula.lean L65](lean/finite-game/StationaryFormula.lean#L65) |
| `Replacement.Ground.solution_eq` | [Solutions.lean L48](lean/finite-game/Solutions.lean#L48) |
| `Replacement.Ground.thermal_bound` | [Frozen.lean L27](lean/finite-game/Frozen.lean#L27) |
| `Replacement.Ground.solution_bracket` | [GroundLimit.lean L27](lean/finite-game/GroundLimit.lean#L27) |
| `Replacement.Ground.frozen_game` | [GroundLimit.lean L42](lean/finite-game/GroundLimit.lean#L42) |
| `Replacement.Ground.energy_game` | [GroundLimit.lean L53](lean/finite-game/GroundLimit.lean#L53) |
| `Replacement.Ground.optimum_game` | [SatGame.lean L22](lean/finite-game/SatGame.lean#L22) |
| `Replacement.Ground.sample_variance` | [Martingale.lean L33](lean/finite-game/Martingale.lean#L33) |
| `Replacement.Ground.signed_ground_state` | [MaxXOR.lean L20](lean/finite-game/MaxXOR.lean#L20) |
| `Replacement.Ground.signed_XOR` | [MaxXOR.lean L26](lean/finite-game/MaxXOR.lean#L26) |
| `Replacement.Ground.max_three_XOR` | [MaxXOR.lean L33](lean/finite-game/MaxXOR.lean#L33) |
| `Replacement.Ground.collision_prob` | [Collision.lean L62](lean/finite-game/Collision.lean#L62) |
| `Replacement.Ground.distinct_error` | [Distinct.lean L65](lean/finite-game/Distinct.lean#L65) |
| `Replacement.Ground.signed_distinct` | [DistinctLimit.lean L46](lean/finite-game/DistinctLimit.lean#L46) |
| `Replacement.Ground.max_three_distinct` | [DistinctLimit.lean L52](lean/finite-game/DistinctLimit.lean#L52) |
| `Replacement.CSP.shuffled` | [Reorder.lean L44](lean/finite-game/Reorder.lean#L44) |
| `Replacement.CSP.switch_self` | [Reorder.lean L63](lean/finite-game/Reorder.lean#L63) |
| `Replacement.CSP.slot_flip` | [Reorder.lean L74](lean/finite-game/Reorder.lean#L74) |
| `Replacement.CSP.unary_reversal` | [Reorder.lean L86](lean/finite-game/Reorder.lean#L86) |
| `Replacement.CSP.pressure_shuffle` | [Unshuffle.lean L59](lean/finite-game/Unshuffle.lean#L59) |
| `Replacement.CSP.literal_formula` | [Unshuffle.lean L64](lean/finite-game/Unshuffle.lean#L64) |
| `Replacement.CSP.opt_regular` | [Objective.lean L35](lean/finite-game/Objective.lean#L35) |
| `Replacement.CSP.squeeze` | [Objective.lean L58](lean/finite-game/Objective.lean#L58) |
| `Replacement.CSP.thermal_bound` | [ThermalCSP.lean L26](lean/finite-game/ThermalCSP.lean#L26) |
| `Replacement.CSP.solution_bracket` | [Optimum.lean L29](lean/finite-game/Optimum.lean#L29) |
| `Replacement.CSP.frozen_game` | [Optimum.lean L44](lean/finite-game/Optimum.lean#L44) |
| `Replacement.CSP.energy_game` | [Optimum.lean L55](lean/finite-game/Optimum.lean#L55) |
| `Replacement.CSP.max_csp` | [Optimum.lean L75](lean/finite-game/Optimum.lean#L75) |
| `Replacement.CSP.optimum_count` | [Predicates.lean L47](lean/finite-game/Predicates.lean#L47) |
| `Replacement.CSP.distinct_csp` | [Predicates.lean L61](lean/finite-game/Predicates.lean#L61) |
| `Replacement.CSP.max_predicate` | [Predicates.lean L67](lean/finite-game/Predicates.lean#L67) |
| `Replacement.CSP.max_three_sat` | [Predicates.lean L83](lean/finite-game/Predicates.lean#L83) |

**odd-spin**

| Root | Source |
| --- | --- |
| `OddSpin.Twist.cancel_13` | [Twist.lean L46](lean/odd-spin/OddSpin/Twist.lean#L46) |
| `OddSpin.Twist.residual_135` | [Twist.lean L55](lean/odd-spin/OddSpin/Twist.lean#L55) |
| `OddSpin.Twist.mixed_coeff` | [Twist.lean L62](lean/odd-spin/OddSpin/Twist.lean#L62) |
| `OddSpin.Twist.mixed_scale` | [Twist.lean L70](lean/odd-spin/OddSpin/Twist.lean#L70) |
| `OddSpin.Twist.edge_identity` | [Twist.lean L99](lean/odd-spin/OddSpin/Twist.lean#L99) |
| `OddSpin.Twist.edge_bound` | [Twist.lean L116](lean/odd-spin/OddSpin/Twist.lean#L116) |
| `OddSpin.Twist.fourGap_lower` | [SignGap.lean L36](lean/odd-spin/OddSpin/SignGap.lean#L36) |
| `OddSpin.Twist.integrated_separation` | [Average.lean L71](lean/odd-spin/OddSpin/Average.lean#L71) |
| `OddSpin.Twist.uniform_threshold` | [Uniform.lean L52](lean/odd-spin/OddSpin/Uniform.lean#L52) |
| `OddSpin.Twist.common_loss` | [Uniform.lean L73](lean/odd-spin/OddSpin/Uniform.lean#L73) |
| `OddSpin.Twist.signed_average` | [Uniform.lean L40](lean/odd-spin/OddSpin/Uniform.lean#L40) |
| `OddSpin.Twist.group_moment` | [Moments.lean L19](lean/odd-spin/OddSpin/Moments.lean#L19) |
| `OddSpin.Twist.edge_expectation` | [Moments.lean L59](lean/odd-spin/OddSpin/Moments.lean#L59) |
| `OddSpin.Twist.signed_site` | [SiteEstimate.lean L77](lean/odd-spin/OddSpin/SiteEstimate.lean#L77) |
| `OddSpin.Twist.projected_bound` | [Bivariate.lean L118](lean/odd-spin/OddSpin/Bivariate.lean#L118) |
| `OddSpin.Twist.cubic_constant` | [Cubic.lean L31](lean/odd-spin/OddSpin/Cubic.lean#L31) |
| `OddSpin.Twist.cubic_site` | [Cubic.lean L57](lean/odd-spin/OddSpin/Cubic.lean#L57) |
| `OddSpin.Twist.cubic_separation` | [Cubic.lean L70](lean/odd-spin/OddSpin/Cubic.lean#L70) |
| `OddSpin.Binomial.hasSum` | [Binomial.lean L74](lean/odd-spin/OddSpin/Binomial.lean#L74) |
| `OddSpin.Binomial.signed_sum` | [Binomial.lean L98](lean/odd-spin/OddSpin/Binomial.lean#L98) |
| `OddSpin.Join.join_weights` | [Gram.lean L22](lean/odd-spin/OddSpin/Gram.lean#L22) |
| `OddSpin.Join.sign_series` | [Gram.lean L29](lean/odd-spin/OddSpin/Gram.lean#L29) |
| `OddSpin.Join.odd_moment` | [Gram.lean L47](lean/odd-spin/OddSpin/Gram.lean#L47) |
| `OddSpin.Join.Joining.midpoint` | [Joining.lean L89](lean/odd-spin/OddSpin/Joining.lean#L89) |
| `OddSpin.Join.Expansion.concave` | [Gram.lean L111](lean/odd-spin/OddSpin/Gram.lean#L111) |
| `OddSpin.Join.Expansion.strict` | [Strict.lean L84](lean/odd-spin/OddSpin/Strict.lean#L84) |
| `OddSpin.Kernel.gap_gram` | [Direct.lean L55](lean/odd-spin/OddSpin/Direct.lean#L55) |
| `OddSpin.Kernel.poisson_concave` | [Bound.lean L140](lean/odd-spin/OddSpin/Bound.lean#L140) |
| `OddSpin.Kernel.poisson_strict` | [Bound.lean L146](lean/odd-spin/OddSpin/Bound.lean#L146) |
| `OddSpin.Contact.secant` | [Secant.lean L18](lean/odd-spin/OddSpin/Secant.lean#L18) |
| `OddSpin.Contact.product_secant` | [Secant.lean L67](lean/odd-spin/OddSpin/Secant.lean#L67) |
| `OddSpin.Contact.product_feasible` | [Secant.lean L76](lean/odd-spin/OddSpin/Secant.lean#L76) |
| `OddSpin.Contact.arity` | [Secant.lean L62](lean/odd-spin/OddSpin/Secant.lean#L62) |
| `OddSpin.Contact.admissible` | [Secant.lean L22](lean/odd-spin/OddSpin/Secant.lean#L22) |
| `OddSpin.Contact.boundary` | [Secant.lean L33](lean/odd-spin/OddSpin/Secant.lean#L33) |
| `OddSpin.Contact.low_increment` | [Secant.lean L40](lean/odd-spin/OddSpin/Secant.lean#L40) |
| `OddSpin.Contact.response_norm` | [Secant.lean L44](lean/odd-spin/OddSpin/Secant.lean#L44) |
| `OddSpin.Contact.contraction` | [Secant.lean L47](lean/odd-spin/OddSpin/Secant.lean#L47) |
| `OddSpin.Tree.coefficients` | [TwoLeaf.lean L17](lean/odd-spin/OddSpin/TwoLeaf.lean#L17) |
| `OddSpin.Tree.absolute_weight` | [TwoLeaf.lean L37](lean/odd-spin/OddSpin/TwoLeaf.lean#L37) |
| `OddSpin.Tree.signed_classes` | [TwoLeaf.lean L45](lean/odd-spin/OddSpin/TwoLeaf.lean#L45) |
| `OddSpin.Tree.singleton` | [TwoLeaf.lean L56](lean/odd-spin/OddSpin/TwoLeaf.lean#L56) |
| `OddSpin.Tree.polarized_bound` | [TwoLeaf.lean L62](lean/odd-spin/OddSpin/TwoLeaf.lean#L62) |
| `OddSpin.Tree.square_average` | [TwoLeaf.lean L68](lean/odd-spin/OddSpin/TwoLeaf.lean#L68) |
| `OddSpin.Tree.retain` | [TwoLeaf.lean L74](lean/odd-spin/OddSpin/TwoLeaf.lean#L74) |
| `OddSpin.Vector.logit_posDef` | [Softmax.lean L93](lean/odd-spin/OddSpin/Softmax.lean#L93) |
| `OddSpin.Vector.logit_deriv` | [Softmax.lean L117](lean/odd-spin/OddSpin/Softmax.lean#L117) |
| `OddSpin.Vector.covariance_deriv` | [Curvature.lean L44](lean/odd-spin/OddSpin/Curvature.lean#L44) |
| `OddSpin.Vector.covariance_second` | [Curvature.lean L65](lean/odd-spin/OddSpin/Curvature.lean#L65) |
| `OddSpin.Vector.curvature_entry` | [Curvature.lean L80](lean/odd-spin/OddSpin/Curvature.lean#L80) |
| `OddSpin.Vector.square_trace` | [Polar.lean L19](lean/odd-spin/OddSpin/Polar.lean#L19) |
| `OddSpin.Vector.cov_polar` | [Polar.lean L76](lean/odd-spin/OddSpin/Polar.lean#L76) |
| `OddSpin.Vector.contract_normalized` | [Nakano.lean L64](lean/odd-spin/OddSpin/Nakano.lean#L64) |
| `OddSpin.Vector.cancel_density` | [Weighted.lean L23](lean/odd-spin/OddSpin/Weighted.lean#L23) |
| `OddSpin.Vector.weighted_nakano` | [Weighted.lean L41](lean/odd-spin/OddSpin/Weighted.lean#L41) |
| `OddSpin.Vector.observable_deriv` | [Weighted.lean L54](lean/odd-spin/OddSpin/Weighted.lean#L54) |
| `OddSpin.Vector.weighted_half` | [Weighted.lean L46](lean/odd-spin/OddSpin/Weighted.lean#L46) |
| `OddSpin.Vector.pointwise_polar` | [Weighted.lean L66](lean/odd-spin/OddSpin/Weighted.lean#L66) |
| `OddSpin.Vector.variance_bound` | [Weighted.lean L81](lean/odd-spin/OddSpin/Weighted.lean#L81) |
| `OddSpin.Cross.pgf` | [FourStates.lean L15](lean/odd-spin/OddSpin/FourStates.lean#L15) |
| `OddSpin.Cross.log_part_int` | [FourStates.lean L90](lean/odd-spin/OddSpin/FourStates.lean#L90) |
| `OddSpin.Cross.midpoint_bound` | [FourStatesGap.lean L61](lean/odd-spin/OddSpin/FourStatesGap.lean#L61) |
| `OddSpin.Cross.endpoint_bound` | [FourStatesGap.lean L98](lean/odd-spin/OddSpin/FourStatesGap.lean#L98) |
| `OddSpin.Cross.midpoint_failure` | [FourStatesGap.lean L118](lean/odd-spin/OddSpin/FourStatesGap.lean#L118) |
| `OddSpin.Cross.nonconcave` | [FourStatesGap.lean L124](lean/odd-spin/OddSpin/FourStatesGap.lean#L124) |
| `OddSpin.HJ.g_le` | [HjField.lean L34](lean/odd-spin/OddSpin/HjField.lean#L34) |
| `OddSpin.HJ.g_ge` | [HjField.lean L53](lean/odd-spin/OddSpin/HjField.lean#L53) |
| `OddSpin.HJ.gaussian_quadratic` | [HjQuadratic.lean L78](lean/odd-spin/OddSpin/HjQuadratic.lean#L78) |
| `OddSpin.HJ.one_large` | [HjField.lean L81](lean/odd-spin/OddSpin/HjField.lean#L81) |
| `OddSpin.HJ.one_small` | [HjField.lean L99](lean/odd-spin/OddSpin/HjField.lean#L99) |
| `OddSpin.HJ.normal_moments` | [HjQuadratic.lean L11](lean/odd-spin/OddSpin/HjQuadratic.lean#L11) |
| `OddSpin.HJ.profile` | [HjProfile.lean L95](lean/odd-spin/OddSpin/HjProfile.lean#L95) |
| `OddSpin.HJ.pattern_estimate` | [HjGaussianBlock.lean L58](lean/odd-spin/OddSpin/HjGaussianBlock.lean#L58) |
| `OddSpin.HJ.total_cost` | [HjPatterns.lean L68](lean/odd-spin/OddSpin/HjPatterns.lean#L68) |
| `OddSpin.HJ.moment_budget` | [HjPatterns.lean L86](lean/odd-spin/OddSpin/HjPatterns.lean#L86) |
| `OddSpin.HJ.fractional_sum` | [HjPhysical.lean L13](lean/odd-spin/OddSpin/HjPhysical.lean#L13) |
| `OddSpin.HJ.log_bound` | [HjPhysical.lean L41](lean/odd-spin/OddSpin/HjPhysical.lean#L41) |
| `OddSpin.HJ.physical_bound` | [HjPhysical.lean L96](lean/odd-spin/OddSpin/HjPhysical.lean#L96) |
| `OddSpin.HJ.strict_upper` | [HjBarrier.lean L27](lean/odd-spin/OddSpin/HjBarrier.lean#L27) |
| `OddSpin.HJ.no_local` | [HjBarrier.lean L58](lean/odd-spin/OddSpin/HjBarrier.lean#L58) |
| `OddSpin.HJ.evolve` | [HjComparison.lean L96](lean/odd-spin/OddSpin/HjComparison.lean#L96) |
| `OddSpin.HJ.restart_eq` | [HjGap.lean L27](lean/odd-spin/OddSpin/HjGap.lean#L27) |
| `OddSpin.HJ.endpoint_eq` | [HjGap.lean L34](lean/odd-spin/OddSpin/HjGap.lean#L34) |
| `OddSpin.HJ.prediction` | [HjGap.lean L62](lean/odd-spin/OddSpin/HjGap.lean#L62) |
| `OddSpin.HJ.finite_gap` | [HjGap.lean L87](lean/odd-spin/OddSpin/HjGap.lean#L87) |
| `OddSpin.HJ.strict_limits` | [HjGap.lean L93](lean/odd-spin/OddSpin/HjGap.lean#L93) |
| `OddSpin.Boolean.value_change` | [Evaluation.lean L70](lean/odd-spin/OddSpin/Evaluation.lean#L70) |
| `OddSpin.Boolean.normalized_log` | [Message.lean L38](lean/odd-spin/OddSpin/Message.lean#L38) |
| `OddSpin.Boolean.conditional_message` | [Message.lean L62](lean/odd-spin/OddSpin/Message.lean#L62) |
| `OddSpin.Boolean.literal` | [Message.lean L85](lean/odd-spin/OddSpin/Message.lean#L85) |
| `OddSpin.Boolean.literal_difference` | [Message.lean L96](lean/odd-spin/OddSpin/Message.lean#L96) |
| `OddSpin.Boolean.secant` | [Message.lean L105](lean/odd-spin/OddSpin/Message.lean#L105) |
| `OddSpin.Boolean.split_slot` | [Columns.lean L73](lean/odd-spin/OddSpin/Columns.lean#L73) |
| `OddSpin.Boolean.one_position` | [Literal.lean L59](lean/odd-spin/OddSpin/Literal.lean#L59) |
| `OddSpin.Boolean.signed_table_step` | [Assembly.lean L79](lean/odd-spin/OddSpin/Assembly.lean#L79) |
| `OddSpin.Boolean.signed_table_secant` | [Assembly.lean L87](lean/odd-spin/OddSpin/Assembly.lean#L87) |
| `OddSpin.Boolean.outgoing_legal` | [BoundedMessage.lean L87](lean/odd-spin/OddSpin/BoundedMessage.lean#L87) |
| `OddSpin.Boolean.signed_table_admissible` | [BoundedMessage.lean L98](lean/odd-spin/OddSpin/BoundedMessage.lean#L98) |
| `OddSpin.Regular.input_nonnegative` | [Negative.lean L23](lean/odd-spin/OddSpin/Negative.lean#L23) |
| `OddSpin.Regular.arm_distribution` | [Negative.lean L36](lean/odd-spin/OddSpin/Negative.lean#L36) |
| `OddSpin.Regular.negative_output` | [NegativeGap.lean L77](lean/odd-spin/OddSpin/NegativeGap.lean#L77) |
| `OddSpin.HJ.dot_law` | [HjNormal.lean L25](lean/odd-spin/OddSpin/HjNormal.lean#L25) |
| `OddSpin.HJ.gramAt_eq` | [HjModel.lean L29](lean/odd-spin/OddSpin/HjModel.lean#L29) |
| `OddSpin.HJ.signs_integrated` | [HjReduction.lean L19](lean/odd-spin/OddSpin/HjReduction.lean#L19) |
| `OddSpin.HJ.prior_normalized` | [HjPrior.lean L19](lean/odd-spin/OddSpin/HjPrior.lean#L19) |
| `OddSpin.HJ.prior_identity` | [HjPrior.lean L28](lean/odd-spin/OddSpin/HjPrior.lean#L28) |
| `OddSpin.HJ.read_write` | [HjSix.lean L29](lean/odd-spin/OddSpin/HjSix.lean#L29) |
| `OddSpin.HJ.read_injective` | [HjSix.lean L47](lean/odd-spin/OddSpin/HjSix.lean#L47) |
| `OddSpin.HJ.psi_heat` | [HjTower.lean L67](lean/odd-spin/OddSpin/HjTower.lean#L67) |
| `OddSpin.HJ.psi_pure` | [HjTower.lean L61](lean/odd-spin/OddSpin/HjTower.lean#L61) |
| `OddSpin.HJ.radius_compact` | [HjCompact.lean L54](lean/odd-spin/OddSpin/HjCompact.lean#L54) |
| `OddSpin.HJ.initial_from_recursion` | [HjInitial.lean L38](lean/odd-spin/OddSpin/HjInitial.lean#L38) |
| `OddSpin.HJ.ham_vector` | [HjEquation.lean L55](lean/odd-spin/OddSpin/HjEquation.lean#L55) |
| `OddSpin.HJ.projected_subsolution` | [HjCounterexample.lean L14](lean/odd-spin/OddSpin/HjCounterexample.lean#L14) |
| `OddSpin.HJ.six_state_counterexample` | [HjCounterexample.lean L48](lean/odd-spin/OddSpin/HjCounterexample.lean#L48) |
| `OddSpin.HJ.limit_counterexample` | [HjCounterexample.lean L53](lean/odd-spin/OddSpin/HjCounterexample.lean#L53) |
| `OddSpin.HJ.strict_at_every_size` | [HjPhysicalLimit.lean L59](lean/odd-spin/OddSpin/HjPhysicalLimit.lean#L59) |
| `OddSpin.HJ.hj_false` | [HjPhysicalLimit.lean L65](lean/odd-spin/OddSpin/HjPhysicalLimit.lean#L65) |
| `OddSpin.OneStep.choose_tilt` | [ChooseTilt.lean L121](lean/odd-spin/OddSpin/ChooseTilt.lean#L121) |
| `OddSpin.OneStep.product_mix` | [Groups.lean L93](lean/odd-spin/OddSpin/Groups.lean#L93) |
| `OddSpin.OneStep.debias` | [Groups.lean L78](lean/odd-spin/OddSpin/Groups.lean#L78) |
| `OddSpin.OneStep.append_pair` | [Background.lean L32](lean/odd-spin/OddSpin/Background.lean#L32) |
| `OddSpin.OneStep.edge_cost` | [EdgeIntegral.lean L148](lean/odd-spin/OddSpin/EdgeIntegral.lean#L148) |
| `OddSpin.OneStep.pair_gain` | [PairLoss.lean L112](lean/odd-spin/OddSpin/PairLoss.lean#L112) |
| `OddSpin.OneStep.site_loss` | [PoissonLoss.lean L91](lean/odd-spin/OddSpin/PoissonLoss.lean#L91) |
| `OddSpin.OneStep.separation` | [Mechanism.lean L68](lean/odd-spin/OddSpin/Mechanism.lean#L68) |
| `OddSpin.OneStep.gaussian_form_pos` | [TiltedNormal.lean L102](lean/odd-spin/OddSpin/TiltedNormal.lean#L102) |
| `OddSpin.OneStep.most_good` | [GramMargin.lean L136](lean/odd-spin/OddSpin/GramMargin.lean#L136) |
| `OddSpin.OneStep.gaussian_witness` | [GaussianCriterion.lean L52](lean/odd-spin/OddSpin/GaussianCriterion.lean#L52) |
| `OddSpin.Mesh.diagonal_one` | [MeshValue.lean L148](lean/odd-spin/OddSpin/MeshValue.lean#L148) |
| `OddSpin.Mesh.le_one_step` | [MeshValue.lean L154](lean/odd-spin/OddSpin/MeshValue.lean#L154) |
| `OddSpin.Physical.normalize` | [PressureBridge.lean L50](lean/odd-spin/OddSpin/PressureBridge.lean#L50) |
| `OddSpin.Physical.strict_of_phase` | [PressureBridge.lean L66](lean/odd-spin/OddSpin/PressureBridge.lean#L66) |
| `OddSpin.Physical.strict_of_attainment` | [PressureBridge.lean L81](lean/odd-spin/OddSpin/PressureBridge.lean#L81) |
| `OddSpin.OneStep.BlockEstimates.root_limit` | [BlockLimit.lean L81](lean/odd-spin/OddSpin/BlockLimit.lean#L81) |
| `OddSpin.Replica.replicon` | [Replicon.lean L41](lean/odd-spin/OddSpin/Replicon.lean#L41) |
| `OddSpin.Replica.perturbed` | [Replicon.lean L92](lean/odd-spin/OddSpin/Replicon.lean#L92) |
| `OddSpin.Replica.mean_zero` | [ReplicaKernel.lean L139](lean/odd-spin/OddSpin/ReplicaKernel.lean#L139) |
| `OddSpin.Replica.pair_secant` | [PairPowers.lean L65](lean/odd-spin/OddSpin/PairPowers.lean#L65) |
| `OddSpin.Moment.exact_projection` | [Contraction.lean L64](lean/odd-spin/OddSpin/Contraction.lean#L64) |
| `OddSpin.Moment.projection_and_moments` | [Profiles.lean L61](lean/odd-spin/OddSpin/Profiles.lean#L61) |
| `OddSpin.Moment.strict_of_chords` | [Profiles.lean L77](lean/odd-spin/OddSpin/Profiles.lean#L77) |
| `OddSpin.Moment.normal_id` | [MomentRules.lean L71](lean/odd-spin/OddSpin/MomentRules.lean#L71) |
| `OddSpin.Moment.near_proj` | [Cut.lean L101](lean/odd-spin/OddSpin/Cut.lean#L101) |
| `OddSpin.Moment.Stable.eventual` | [Stability.lean L82](lean/odd-spin/OddSpin/Stability.lean#L82) |
| `OddSpin.OneStep.atMoment_eq` | [Stability.lean L39](lean/odd-spin/OddSpin/Stability.lean#L39) |
| `OddSpin.Heat.stein` | [GaussIntegral.lean L44](lean/odd-spin/OddSpin/GaussIntegral.lean#L44) |
| `OddSpin.Heat.H_add_time` | [HeatParam.lean L92](lean/odd-spin/OddSpin/HeatParam.lean#L92) |
| `OddSpin.Heat.variance` | [HeatDerivative.lean L51](lean/odd-spin/OddSpin/HeatDerivative.lean#L51) |
| `OddSpin.Heat.flow` | [HeatFlow.lean L100](lean/odd-spin/OddSpin/HeatFlow.lean#L100) |
| `OddSpin.Heat.Leaf.dt_value` | [StepJet.lean L97](lean/odd-spin/OddSpin/StepJet.lean#L97) |
| `OddSpin.Heat.Leaf.dt_gain` | [StepJet.lean L108](lean/odd-spin/OddSpin/StepJet.lean#L108) |
| `OddSpin.Heat.Leaf.susc_lo` | [StepBounds.lean L14](lean/odd-spin/OddSpin/StepBounds.lean#L14) |
| `OddSpin.Heat.Leaf.susc_hi` | [StepBounds.lean L30](lean/odd-spin/OddSpin/StepBounds.lean#L30) |
| `OddSpin.Heat.Leaf.add_step` | [HeatStep.lean L91](lean/odd-spin/OddSpin/HeatStep.lean#L91) |
| `OddSpin.Heat.comparison` | [Comparison.lean L49](lean/odd-spin/OddSpin/Comparison.lean#L49) |
| `OddSpin.Heat.Joint.step` | [Joint.lean L99](lean/odd-spin/OddSpin/Joint.lean#L99) |
| `OddSpin.Heat.Leaf.value_bound` | [Control.lean L80](lean/odd-spin/OddSpin/Control.lean#L80) |
| `OddSpin.Heat.Leaf.feedback_bound` | [Control.lean L146](lean/odd-spin/OddSpin/Control.lean#L146) |
| `OddSpin.Heat.Window.derivative` | [Window.lean L130](lean/odd-spin/OddSpin/Window.lean#L130) |
| `OddSpin.Heat.Window.overlap` | [Gamma.lean L39](lean/odd-spin/OddSpin/Gamma.lean#L39) |
| `OddSpin.Heat.Window.transport` | [Duhamel.lean L115](lean/odd-spin/OddSpin/Duhamel.lean#L115) |
| `OddSpin.Heat.continuous_gamma` | [Switch.lean L93](lean/odd-spin/OddSpin/Switch.lean#L93) |
| `OddSpin.Heat.continuous_curvature` | [Switch.lean L98](lean/odd-spin/OddSpin/Switch.lean#L98) |
| `OddSpin.Heat.gamma_deriv` | [GammaIdentity.lean L95](lean/odd-spin/OddSpin/GammaIdentity.lean#L95) |
| `OddSpin.Heat.curv_cut` | [GammaIdentity.lean L52](lean/odd-spin/OddSpin/GammaIdentity.lean#L52) |
| `OddSpin.Heat.gamma_cut` | [GammaIdentity.lean L46](lean/odd-spin/OddSpin/GammaIdentity.lean#L46) |
| `OddSpin.Heat.gamma_le` | [GammaIdentity.lean L100](lean/odd-spin/OddSpin/GammaIdentity.lean#L100) |
| `OddSpin.Heat.site_lip` | [DenseTangent.lean L77](lean/odd-spin/OddSpin/DenseTangent.lean#L77) |
| `OddSpin.Heat.step_convex` | [StepStability.lean L102](lean/odd-spin/OddSpin/StepStability.lean#L102) |
| `OddSpin.Heat.site_ref` | [DenseTangent.lean L72](lean/odd-spin/OddSpin/DenseTangent.lean#L72) |
| `OddSpin.Heat.variation` | [DenseTangent.lean L90](lean/odd-spin/OddSpin/DenseTangent.lean#L90) |
| `OddSpin.Heat.tangent` | [DenseTangent.lean L83](lean/odd-spin/OddSpin/DenseTangent.lean#L83) |
| `OddSpin.Heat.strict_ratio` | [Covariance.lean L19](lean/odd-spin/OddSpin/Covariance.lean#L19) |
| `OddSpin.Heat.spread` | [Spread.lean L52](lean/odd-spin/OddSpin/Spread.lean#L52) |
| `OddSpin.Heat.elasticity_mono` | [ShockSlope.lean L60](lean/odd-spin/OddSpin/ShockSlope.lean#L60) |
| `OddSpin.Heat.shock` | [Crossing.lean L117](lean/odd-spin/OddSpin/Crossing.lean#L117) |
| `OddSpin.Heat.stable_reference` | [Support.lean L53](lean/odd-spin/OddSpin/Support.lean#L53) |
| `OddSpin.Heat.find_reference` | [FindReference.lean L64](lean/odd-spin/OddSpin/FindReference.lean#L64) |
| `OddSpin.Heat.cdf_pair` | [Layers.lean L145](lean/odd-spin/OddSpin/Layers.lean#L145) |
| `OddSpin.Heat.Reference.support_bound` | [DenseMinimum.lean L73](lean/odd-spin/OddSpin/DenseMinimum.lean#L73) |
| `OddSpin.Heat.tilt_strict` | [MassSlope.lean L21](lean/odd-spin/OddSpin/MassSlope.lean#L21) |
| `OddSpin.Heat.Reference.mass_exact` | [MassGap.lean L71](lean/odd-spin/OddSpin/MassGap.lean#L71) |
| `OddSpin.Heat.Reference.convergence` | [DenseStability.lean L34](lean/odd-spin/OddSpin/DenseStability.lean#L34) |
| `OddSpin.Heat.dense_point` | [DenseStability.lean L76](lean/odd-spin/OddSpin/DenseStability.lean#L76) |
| `OddSpin.Clock.balance` | [Clock.lean L73](lean/odd-spin/OddSpin/Clock.lean#L73) |
| `OddSpin.Clock.change` | [Clock.lean L94](lean/odd-spin/OddSpin/Clock.lean#L94) |
| `OddSpin.Heat.Reference.euler` | [EulerTest.lean L35](lean/odd-spin/OddSpin/EulerTest.lean#L35) |
| `OddSpin.Heat.Reference.no_plateau` | [MoveLimit.lean L35](lean/odd-spin/OddSpin/MoveLimit.lean#L35) |
| `OddSpin.Moment.Chosen.movable` | [Attainment.lean L77](lean/odd-spin/OddSpin/Attainment.lean#L77) |
| `OddSpin.Moment.locate` | [TimeReduction.lean L51](lean/odd-spin/OddSpin/TimeReduction.lean#L51) |
| `OddSpin.Moment.locate_of_weak` | [WeakLimit.lean L43](lean/odd-spin/OddSpin/WeakLimit.lean#L43) |
| `OddSpin.Tree.fresh_ball` | [BranchMass.lean L78](lean/odd-spin/OddSpin/BranchMass.lean#L78) |
| `OddSpin.Tree.sample` | [Exchange.lean L84](lean/odd-spin/OddSpin/Exchange.lean#L84) |
| `OddSpin.Tree.marginal` | [Exchange.lean L107](lean/odd-spin/OddSpin/Exchange.lean#L107) |
| `OddSpin.Tree.exchange_two` | [TwoBranches.lean L93](lean/odd-spin/OddSpin/TwoBranches.lean#L93) |
| `OddSpin.Tree.given_sample` | [PartitionLaw.lean L101](lean/odd-spin/OddSpin/PartitionLaw.lean#L101) |
| `OddSpin.Tree.draw_law` | [RandomLaw.lean L55](lean/odd-spin/OddSpin/RandomLaw.lean#L55) |
| `OddSpin.Tree.two_draws` | [Drawing.lean L85](lean/odd-spin/OddSpin/Drawing.lean#L85) |
| `OddSpin.Tree.projecting` | [NameLift.lean L84](lean/odd-spin/OddSpin/NameLift.lean#L84) |
| `OddSpin.Tree.compress` | [Compress.lean L100](lean/odd-spin/OddSpin/Compress.lean#L100) |
| `OddSpin.Link.actual_pressure` | [ActualGraph.lean L72](lean/odd-spin/OddSpin/ActualGraph.lean#L72) |
| `OddSpin.Link.limit` | [PartOne.lean L26](lean/odd-spin/OddSpin/PartOne.lean#L26) |
| `OddSpin.Link.witnesses` | [PartOne.lean L32](lean/odd-spin/OddSpin/PartOne.lean#L32) |
| `OddSpin.Link.upper_limit` | [PartOne.lean L41](lean/odd-spin/OddSpin/PartOne.lean#L41) |
| `OddSpin.Layer.testD` | [ForwardDerivative.lean L53](lean/odd-spin/OddSpin/ForwardDerivative.lean#L53) |
| `OddSpin.Layer.evolves` | [Evolution.lean L54](lean/odd-spin/OddSpin/Evolution.lean#L54) |
| `OddSpin.Layer.remainder` | [TreeTaylor.lean L54](lean/odd-spin/OddSpin/TreeTaylor.lean#L54) |
| `OddSpin.Layer.expand` | [Evolution.lean L67](lean/odd-spin/OddSpin/Evolution.lean#L67) |
| `OddSpin.Layer.extra_rule` | [BranchMassRule.lean L18](lean/odd-spin/OddSpin/BranchMassRule.lean#L18) |
| `OddSpin.Layer.logSeries` | [LogMoment.lean L72](lean/odd-spin/OddSpin/LogMoment.lean#L72) |
| `OddSpin.Layer.signedSeries` | [EvenTerms.lean L49](lean/odd-spin/OddSpin/EvenTerms.lean#L49) |
| `OddSpin.Layer.local_replace` | [WeakInsertion.lean L90](lean/odd-spin/OddSpin/WeakInsertion.lean#L90) |
| `OddSpin.Layer.uniform_hessian` | [Leading.lean L63](lean/odd-spin/OddSpin/Leading.lean#L63) |
| `OddSpin.Layer.insert_log` | [InteractionLog.lean L36](lean/odd-spin/OddSpin/InteractionLog.lean#L36) |
| `OddSpin.Layer.log_replace` | [InteractionLog.lean L53](lean/odd-spin/OddSpin/InteractionLog.lean#L53) |
| `OddSpin.Layer.scaled_pairing` | [ResponseSeries.lean L68](lean/odd-spin/OddSpin/ResponseSeries.lean#L68) |
| `OddSpin.Layer.rms_slot_le` | [Coordinates.lean L90](lean/odd-spin/OddSpin/Coordinates.lean#L90) |
| `OddSpin.Layer.encode_post` | [Backwards.lean L65](lean/odd-spin/OddSpin/Backwards.lean#L65) |
| `OddSpin.Layer.posterior_add` | [Packet.lean L95](lean/odd-spin/OddSpin/Packet.lean#L95) |
| `OddSpin.Layer.revenue_add` | [Packet.lean L78](lean/odd-spin/OddSpin/Packet.lean#L78) |
| `OddSpin.Join.Lips.deriv` | [PoissonPath.lean L70](lean/odd-spin/OddSpin/PoissonPath.lean#L70) |
| `OddSpin.Layer.compare_values` | [CompareStars.lean L18](lean/odd-spin/OddSpin/CompareStars.lean#L18) |
| `OddSpin.Layer.compare_old` | [CompareStars.lean L67](lean/odd-spin/OddSpin/CompareStars.lean#L67) |
| `OddSpin.Layer.poisson_response` | [AveragedLinear.lean L84](lean/odd-spin/OddSpin/AveragedLinear.lean#L84) |
| `OddSpin.Layer.support_end` | [Supporting.lean L81](lean/odd-spin/OddSpin/Supporting.lean#L81) |
| `OddSpin.Join.Joining.uniform` | [StrictCost.lean L38](lean/odd-spin/OddSpin/StrictCost.lean#L38) |
| `OddSpin.Join.no_discrepancy` | [StrictCost.lean L62](lean/odd-spin/OddSpin/StrictCost.lean#L62) |
| `OddSpin.Layer.axis_eq` | [GapFormula.lean L44](lean/odd-spin/OddSpin/GapFormula.lean#L44) |
| `OddSpin.Layer.contact_cost` | [GapFormula.lean L62](lean/odd-spin/OddSpin/GapFormula.lean#L62) |
| `OddSpin.Layer.thinner` | [Thinning.lean L70](lean/odd-spin/OddSpin/Thinning.lean#L70) |
| `OddSpin.Layer.mixture_posterior` | [BlendRule.lean L61](lean/odd-spin/OddSpin/BlendRule.lean#L61) |
| `OddSpin.Layer.finite_uniform` | [ProbeUniform.lean L73](lean/odd-spin/OddSpin/ProbeUniform.lean#L73) |
| `OddSpin.Layer.cost_difference` | [SiteDifference.lean L59](lean/odd-spin/OddSpin/SiteDifference.lean#L59) |
| `OddSpin.Layer.count_error` | [PoissonCount.lean L29](lean/odd-spin/OddSpin/PoissonCount.lean#L29) |
| `OddSpin.Layer.dePoisson_value` | [Removal.lean L59](lean/odd-spin/OddSpin/Removal.lean#L59) |
| `OddSpin.Layer.dePoisson_post` | [Removal.lean L65](lean/odd-spin/OddSpin/Removal.lean#L65) |
| `OddSpin.Heat.Three.clt` | [SignWalk.lean L52](lean/odd-spin/OddSpin/SignWalk.lean#L52) |
| `OddSpin.Heat.dice_error` | [HeatDice.lean L58](lean/odd-spin/OddSpin/HeatDice.lean#L58) |
| `OddSpin.Heat.obs_clt` | [WalkMoments.lean L64](lean/odd-spin/OddSpin/WalkMoments.lean#L64) |
| `OddSpin.Layer.pair_cdf` | [PairProfile.lean L71](lean/odd-spin/OddSpin/PairProfile.lean#L71) |
| `OddSpin.Layer.decompose` | [Rises.lean L93](lean/odd-spin/OddSpin/Rises.lean#L93) |
| `OddSpin.Layer.Rises.site_eq` | [RisingHeat.lean L101](lean/odd-spin/OddSpin/RisingHeat.lean#L101) |
| `OddSpin.Layer.Rises.builds` | [Signals.lean L72](lean/odd-spin/OddSpin/Signals.lean#L72) |
| `OddSpin.Layer.Rises.revenue` | [WalkSite.lean L56](lean/odd-spin/OddSpin/WalkSite.lean#L56) |
| `OddSpin.Layer.Rises.one_swap` | [FieldSwap.lean L17](lean/odd-spin/OddSpin/FieldSwap.lean#L17) |
| `OddSpin.Layer.all_swap` | [FieldSwap.lean L86](lean/odd-spin/OddSpin/FieldSwap.lean#L86) |
| `OddSpin.Layer.small_limit` | [SmallMarkLimit.lean L66](lean/odd-spin/OddSpin/SmallMarkLimit.lean#L66) |
| `OddSpin.Layer.site_value` | [SmallMarkLimit.lean L79](lean/odd-spin/OddSpin/SmallMarkLimit.lean#L79) |
| `OddSpin.Layer.site_cost` | [SmallMarkLimit.lean L89](lean/odd-spin/OddSpin/SmallMarkLimit.lean#L89) |
| `OddSpin.Layer.thermal_limit` | [ThermalLimit.lean L93](lean/odd-spin/OddSpin/ThermalLimit.lean#L93) |
| `OddSpin.Layer.merge_grids` | [Padding.lean L34](lean/odd-spin/OddSpin/Padding.lean#L34) |
| `OddSpin.Layer.Pad.same_reply` | [CommonGrid.lean L47](lean/odd-spin/OddSpin/CommonGrid.lean#L47) |
| `OddSpin.Layer.all_response_lip` | [UniformMetric.lean L75](lean/odd-spin/OddSpin/UniformMetric.lean#L75) |
| `OddSpin.Layer.all_support` | [UniformMetric.lean L84](lean/odd-spin/OddSpin/UniformMetric.lean#L84) |
| `OddSpin.Layer.slice_variation` | [Slice.lean L75](lean/odd-spin/OddSpin/Slice.lean#L75) |
| `OddSpin.Layer.displacement` | [GridMove.lean L136](lean/odd-spin/OddSpin/GridMove.lean#L136) |
| `OddSpin.Layer.domain_compact` | [TreeCompact.lean L89](lean/odd-spin/OddSpin/TreeCompact.lean#L89) |
| `OddSpin.Layer.domain_acts` | [TimeGrid.lean L118](lean/odd-spin/OddSpin/TimeGrid.lean#L118) |
| `OddSpin.Layer.arena` | [BoxAlgebra.lean L163](lean/odd-spin/OddSpin/BoxAlgebra.lean#L163) |
| `OddSpin.Layer.time_estimate` | [TimeModulus.lean L52](lean/odd-spin/OddSpin/TimeModulus.lean#L52) |
| `OddSpin.Layer.time_modulus` | [TimeModulus.lean L70](lean/odd-spin/OddSpin/TimeModulus.lean#L70) |
| `OddSpin.Layer.domain_mul` | [BoxAlgebra.lean L86](lean/odd-spin/OddSpin/BoxAlgebra.lean#L86) |
| `OddSpin.Layer.domain_mix` | [BoxAlgebra.lean L105](lean/odd-spin/OddSpin/BoxAlgebra.lean#L105) |
| `OddSpin.Layer.Graph.contact` | [ContactLimit.lean L51](lean/odd-spin/OddSpin/ContactLimit.lean#L51) |
| `OddSpin.Layer.completed_cost` | [CommonStar.lean L79](lean/odd-spin/OddSpin/CommonStar.lean#L79) |
| `OddSpin.Layer.game_regular` | [CommonStar.lean L46](lean/odd-spin/OddSpin/CommonStar.lean#L46) |
| `OddSpin.Layer.strict_touch` | [CommonStar.lean L53](lean/odd-spin/OddSpin/CommonStar.lean#L53) |
| `OddSpin.Layer.near_thermal` | [ResponseLimit.lean L78](lean/odd-spin/OddSpin/ResponseLimit.lean#L78) |
| `OddSpin.Layer.test_reference` | [RefCheck.lean L47](lean/odd-spin/OddSpin/RefCheck.lean#L47) |
| `OddSpin.Layer.read_three` | [ReadTriple.lean L53](lean/odd-spin/OddSpin/ReadTriple.lean#L53) |
| `OddSpin.Layer.read_four` | [ReadFour.lean L53](lean/odd-spin/OddSpin/ReadFour.lean#L53) |
| `OddSpin.Layer.test_form` | [ProjectionTests.lean L75](lean/odd-spin/OddSpin/ProjectionTests.lean#L75) |
| `OddSpin.Layer.thermal_tests` | [ThermalTests.lean L52](lean/odd-spin/OddSpin/ThermalTests.lean#L52) |
| `OddSpin.Layer.closed_chord` | [ClosedChord.lean L21](lean/odd-spin/OddSpin/ClosedChord.lean#L21) |
| `OddSpin.Layer.has_chord` | [ExactTest.lean L17](lean/odd-spin/OddSpin/ExactTest.lean#L17) |
| `OddSpin.Layer.sample_rows` | [ArrayLaw.lean L55](lean/odd-spin/OddSpin/ArrayLaw.lean#L55) |
| `OddSpin.Layer.project_mark` | [ArrayLaw.lean L72](lean/odd-spin/OddSpin/ArrayLaw.lean#L72) |
| `OddSpin.Layer.approximate_direct` | [FiniteSupport.lean L70](lean/odd-spin/OddSpin/FiniteSupport.lean#L70) |
| `OddSpin.Layer.read_cylinder` | [Rectangles.lean L98](lean/odd-spin/OddSpin/Rectangles.lean#L98) |
| `OddSpin.Layer.sym_mem` | [Fan.lean L69](lean/odd-spin/OddSpin/Fan.lean#L69) |
| `OddSpin.Layer.projected_mem` | [Fan.lean L75](lean/odd-spin/OddSpin/Fan.lean#L75) |
| `OddSpin.Layer.sym_power` | [PowerKernel.lean L76](lean/odd-spin/OddSpin/PowerKernel.lean#L76) |
| `OddSpin.Layer.project_response` | [PowerKernel.lean L90](lean/odd-spin/OddSpin/PowerKernel.lean#L90) |
| `OddSpin.Layer.edge_value` | [EdgeLaw.lean L118](lean/odd-spin/OddSpin/EdgeLaw.lean#L118) |
| `OddSpin.Layer.fan_price` | [FanPrice.lean L77](lean/odd-spin/OddSpin/FanPrice.lean#L77) |
| `OddSpin.Layer.site_value_at` | [SiteLaw.lean L70](lean/odd-spin/OddSpin/SiteLaw.lean#L70) |
| `OddSpin.Layer.evaluate` | [Evaluate.lean L33](lean/odd-spin/OddSpin/Evaluate.lean#L33) |
| `OddSpin.Layer.project_one` | [PhaseReal.lean L76](lean/odd-spin/OddSpin/PhaseReal.lean#L76) |
| `OddSpin.Layer.realize_phase` | [PhasePoint.lean L37](lean/odd-spin/OddSpin/PhasePoint.lean#L37) |
| `OddSpin.Layer.Phase.separation` | [PhasePoint.lean L54](lean/odd-spin/OddSpin/PhasePoint.lean#L54) |
| `OddSpin.Link.dictionary` | [UniformStar.lean L89](lean/odd-spin/OddSpin/UniformStar.lean#L89) |
| `OddSpin.Link.balance` | [UniformStar.lean L79](lean/odd-spin/OddSpin/UniformStar.lean#L79) |
| `OddSpin.Link.partners_pow` | [MenuPower.lean L87](lean/odd-spin/OddSpin/MenuPower.lean#L87) |
| `OddSpin.Link.limit_point` | [ContactGame.lean L73](lean/odd-spin/OddSpin/ContactGame.lean#L73) |
| `OddSpin.Link.best` | [PhysicalLimit.lean L51](lean/odd-spin/OddSpin/PhysicalLimit.lean#L51) |
| `OddSpin.Link.physical_equilibrium` | [PhysicalLimit.lean L71](lean/odd-spin/OddSpin/PhysicalLimit.lean#L71) |
| `OddSpin.Statement.cavity_pressure` | [PartTwo.lean L24](lean/odd-spin/OddSpin/PartTwo.lean#L24) |
| `OddSpin.Statement.exact_one_step` | [PartTwo.lean L58](lean/odd-spin/OddSpin/PartTwo.lean#L58) |
| `OddSpin.Statement.strict_separation` | [PartTwo.lean L85](lean/odd-spin/OddSpin/PartTwo.lean#L85) |
| `OddSpin.Statement.strict_at_finite_parameters` | [PartTwo.lean L99](lean/odd-spin/OddSpin/PartTwo.lean#L99) |
| `OddSpin.Literal.sample` | [UniformMark.lean L99](lean/odd-spin/OddSpin/UniformMark.lean#L99) |
| `OddSpin.Literal.Samples.independent` | [SamplingLaw.lean L40](lean/odd-spin/OddSpin/SamplingLaw.lean#L40) |
| `OddSpin.Literal.Samples.cost` | [UniformEvaluation.lean L78](lean/odd-spin/OddSpin/UniformEvaluation.lean#L78) |
| `OddSpin.Literal.lower_bound` | [UniformBounds.lean L61](lean/odd-spin/OddSpin/UniformBounds.lean#L61) |
| `OddSpin.Literal.one_step_tilt` | [UniformSeparation.lean L51](lean/odd-spin/OddSpin/UniformSeparation.lean#L51) |
| `OddSpin.Literal.phase_witness` | [UniformSeparation.lean L72](lean/odd-spin/OddSpin/UniformSeparation.lean#L72) |
| `OddSpin.Statement.one_step_witness` | [PartTwo.lean L66](lean/odd-spin/OddSpin/PartTwo.lean#L66) |
| `OddSpin.Replica.replicon_L2` | [ReplicaL2.lean L36](lean/odd-spin/OddSpin/ReplicaL2.lean#L36) |
| `OddSpin.Layer.span_response` | [LinearResponse.lean L58](lean/odd-spin/OddSpin/LinearResponse.lean#L58) |
| `OddSpin.Layer.linear_response` | [LinearResponse.lean L16](lean/odd-spin/OddSpin/LinearResponse.lean#L16) |
| `OddSpin.Layer.weighted_gradient` | [ExactGradient.lean L108](lean/odd-spin/OddSpin/ExactGradient.lean#L108) |
| `OddSpin.Layer.domain_convex` | [DomainMean.lean L21](lean/odd-spin/OddSpin/DomainMean.lean#L21) |
| `OddSpin.Layer.undo` | [TimeGrid.lean L110](lean/odd-spin/OddSpin/TimeGrid.lean#L110) |
| `OddSpin.Layer.Rises.finite_response` | [PrescribedHeat.lean L38](lean/odd-spin/OddSpin/PrescribedHeat.lean#L38) |
| `OddSpin.Layer.Rises.lipschitz` | [PrescribedHeat.lean L51](lean/odd-spin/OddSpin/PrescribedHeat.lean#L51) |
| `OddSpin.Layer.Rises.near` | [JointLimit.lean L56](lean/odd-spin/OddSpin/JointLimit.lean#L56) |
| `OddSpin.Layer.Rises.weak_limit` | [JointLimit.lean L24](lean/odd-spin/OddSpin/JointLimit.lean#L24) |
| `OddSpin.Layer.Rises.variance_mark` | [JumpRealization.lean L67](lean/odd-spin/OddSpin/JumpRealization.lean#L67) |
| `OddSpin.Layer.observe_orthogonal` | [ObservedTape.lean L69](lean/odd-spin/OddSpin/ObservedTape.lean#L69) |
| `OddSpin.Layer.Record.spinArray` | [TapeSpins.lean L53](lean/odd-spin/OddSpin/TapeSpins.lean#L53) |
| `OddSpin.Layer.projection_to_fewer_levels` | [RefineProjection.lean L61](lean/odd-spin/OddSpin/RefineProjection.lean#L61) |
| `OddSpin.Layer.projection_from_closure` | [RefineProjection.lean L90](lean/odd-spin/OddSpin/RefineProjection.lean#L90) |
| `OddSpin.Layer.borel_mem` | [BorelDomain.lean L70](lean/odd-spin/OddSpin/BorelDomain.lean#L70) |
| `OddSpin.Layer.compact_in_mean_square` | [HilbertMesh.lean L59](lean/odd-spin/OddSpin/HilbertMesh.lean#L59) |
| `OddSpin.Link.domain_iff_mesh_closure` | [MeshCompletion.lean L72](lean/odd-spin/OddSpin/MeshCompletion.lean#L72) |
| `OddSpin.Literal.conditional_separation` | [ConditionalSeparation.lean L20](lean/odd-spin/OddSpin/ConditionalSeparation.lean#L20) |
| `OddSpin.Literal.Samples.hasLaw` | [SampleMoments.lean L39](lean/odd-spin/OddSpin/SampleMoments.lean#L39) |
| `OddSpin.Literal.ExactPhase.gap` | [UniformPhase.lean L50](lean/odd-spin/OddSpin/UniformPhase.lean#L50) |
| `OddSpin.Literal.realize_phase` | [UniformPhase.lean L31](lean/odd-spin/OddSpin/UniformPhase.lean#L31) |
| `OddSpin.Statement.directing_phase` | [PartTwo.lean L38](lean/odd-spin/OddSpin/PartTwo.lean#L38) |
| `OddSpin.Layer.attained_for` | [AllMinima.lean L21](lean/odd-spin/OddSpin/AllMinima.lean#L21) |
| `OddSpin.Layer.least_iff_solution` | [AllMinima.lean L35](lean/odd-spin/OddSpin/AllMinima.lean#L35) |
| `OddSpin.Layer.project_every` | [AllMinima.lean L65](lean/odd-spin/OddSpin/AllMinima.lean#L65) |
| `OddSpin.Layer.splitMass_eq` | [AllMinima.lean L87](lean/odd-spin/OddSpin/AllMinima.lean#L87) |
| `OddSpin.Layer.every_selection` | [AllMinima.lean L109](lean/odd-spin/OddSpin/AllMinima.lean#L109) |
| `OddSpin.Literal.detect_law` | [WeakMeasure.lean L24](lean/odd-spin/OddSpin/WeakMeasure.lean#L24) |
| `OddSpin.Literal.faithful` | [WeakMeasure.lean L140](lean/odd-spin/OddSpin/WeakMeasure.lean#L140) |
| `OddSpin.Literal.diagonal` | [MinimizerCost.lean L27](lean/odd-spin/OddSpin/MinimizerCost.lean#L27) |
| `OddSpin.Literal.pressure_of_minimizer` | [MinimizerCost.lean L37](lean/odd-spin/OddSpin/MinimizerCost.lean#L37) |
| `OddSpin.Literal.conditional_pressure_gap` | [MinimizerCost.lean L46](lean/odd-spin/OddSpin/MinimizerCost.lean#L46) |
| `OddSpin.Statement.pressure_is_least` | [SelectedPressure.lean L22](lean/odd-spin/OddSpin/SelectedPressure.lean#L22) |
| `OddSpin.Statement.fixed_point_separation` | [SelectedPressure.lean L32](lean/odd-spin/OddSpin/SelectedPressure.lean#L32) |
| `OddSpin.Literal.prefix_cost` | [FinitePrefix.lean L89](lean/odd-spin/OddSpin/FinitePrefix.lean#L89) |
| `OddSpin.Literal.unrestricted_finite` | [FinitePrefix.lean L105](lean/odd-spin/OddSpin/FinitePrefix.lean#L105) |
| `OddSpin.Heat.variance_change` | [VariancePotential.lean L21](lean/odd-spin/OddSpin/VariancePotential.lean#L21) |
| `OddSpin.Heat.Reference.variance_support` | [VariancePotential.lean L48](lean/odd-spin/OddSpin/VariancePotential.lean#L48) |
| `OddSpin.Heat.strict_one_step` | [VariancePotential.lean L73](lean/odd-spin/OddSpin/VariancePotential.lean#L73) |
| `OddSpin.Literal.encode` | [MarkedHierarchy.lean L34](lean/odd-spin/OddSpin/MarkedHierarchy.lean#L34) |
| `OddSpin.Literal.decode` | [MarkedHierarchy.lean L54](lean/odd-spin/OddSpin/MarkedHierarchy.lean#L54) |
| `OddSpin.Literal.represents_box` | [MarkedHierarchy.lean L103](lean/odd-spin/OddSpin/MarkedHierarchy.lean#L103) |
| `OddSpin.Literal.uniform_box` | [MarkedHierarchy.lean L107](lean/odd-spin/OddSpin/MarkedHierarchy.lean#L107) |
| `OddSpin.Literal.closure_iff` | [MarkedHierarchy.lean L114](lean/odd-spin/OddSpin/MarkedHierarchy.lean#L114) |
| `OddSpin.Literal.projection_onto_mesh` | [MarkedHierarchy.lean L130](lean/odd-spin/OddSpin/MarkedHierarchy.lean#L130) |
| `OddSpin.Literal.product_law` | [BorelGames.lean L24](lean/odd-spin/OddSpin/BorelGames.lean#L24) |
| `OddSpin.Literal.times_box` | [BorelProduct.lean L71](lean/odd-spin/OddSpin/BorelProduct.lean#L71) |
| `OddSpin.Literal.signedBond_dot` | [BorelEdge.lean L53](lean/odd-spin/OddSpin/BorelEdge.lean#L53) |
| `OddSpin.Literal.bond_value` | [BorelEdge.lean L72](lean/odd-spin/OddSpin/BorelEdge.lean#L72) |
| `OddSpin.Literal.price_row` | [BorelRows.lean L96](lean/odd-spin/OddSpin/BorelRows.lean#L96) |
| `OddSpin.Literal.fee_star` | [BorelSite.lean L37](lean/odd-spin/OddSpin/BorelSite.lean#L37) |
| `OddSpin.Literal.mesh_identity` | [BorelSite.lean L68](lean/odd-spin/OddSpin/BorelSite.lean#L68) |
| `OddSpin.Statement.fixed_subset` | [BothMinima.lean L23](lean/odd-spin/OddSpin/BothMinima.lean#L23) |
| `OddSpin.Statement.unrestricted_is_least` | [BothMinima.lean L48](lean/odd-spin/OddSpin/BothMinima.lean#L48) |
| `OddSpin.Statement.separation_of_minima` | [BothMinima.lean L73](lean/odd-spin/OddSpin/BothMinima.lean#L73) |
| `OddSpin.Layer.finite_mesh_response` | [MeshResponse.lean L74](lean/odd-spin/OddSpin/MeshResponse.lean#L74) |
| `OddSpin.Layer.finite_comparison` | [MeshResponse.lean L113](lean/odd-spin/OddSpin/MeshResponse.lean#L113) |
| `OddSpin.Statement.corollary_one_one` | [Separation.lean L19](lean/odd-spin/OddSpin/Separation.lean#L19) |
| `OddSpin.Literal.log_moment_zero` | [PositiveLevels.lean L23](lean/odd-spin/OddSpin/PositiveLevels.lean#L23) |
| `OddSpin.Literal.unrestricted_positive` | [PositiveLevels.lean L176](lean/odd-spin/OddSpin/PositiveLevels.lean#L176) |
| `OddSpin.Literal.roll_shift` | [Factorization.lean L32](lean/odd-spin/OddSpin/Factorization.lean#L32) |
| `OddSpin.Literal.independent_roll` | [Factorization.lean L47](lean/odd-spin/OddSpin/Factorization.lean#L47) |
| `OddSpin.Literal.PositiveTrial.functional_eq` | [CountShift.lean L65](lean/odd-spin/OddSpin/CountShift.lean#L65) |
| `OddSpin.Literal.positive_identity` | [PositiveGap.lean L21](lean/odd-spin/OddSpin/PositiveGap.lean#L21) |
| `OddSpin.Literal.strict_counting_bound` | [PositiveGap.lean L49](lean/odd-spin/OddSpin/PositiveGap.lean#L49) |

</details>

## Check the archive and rebuild the PDF

Run in the release root. The manifest covers every file except itself.
On Linux, `sha256sum -c SHA256SUMS` is an alternative.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
build=$(mktemp -d)
for pass in 1 2 3
do
  (cd tex && pdflatex -no-shell-escape -halt-on-error -file-line-error \
    -interaction=nonstopmode -output-directory="$build" odd-spin.tex)
done
cmp odd-spin.pdf "$build/odd-spin.pdf"
```

The reference build uses TeX Live 2026, pdfTeX 1.40.29, LaTeX 2026-11-01,
`amsart` 2.20.6, PGF/TikZ 3.1.12 and Latin Modern. Matching the engine,
packages and fonts matters for byte identity. The A4 paper draws Figure 1
with TikZ in [picture.tex](tex/picture.tex). It needs no external images,
shell commands or bibliography tool. The `\ArchiveURL` macro holds the
Zenodo DOI link used in the data and code availability statement.

## Provenance and optional verification

The two source trees pin their dependencies separately. They can be inspected
without installing Lean. The transcripts in [VERIFICATION.txt](VERIFICATION.txt)
are also present verbatim under their respective projects.

- [Finite game](lean/finite-game/VERIFICATION.txt) pins Lean 4.34.1
  (`5045d0056413266e57c625dcd7c365b10e377c52`) and
  [Mathlib](lean/finite-game/lake-manifest.json) at
  `d13f23b723b8a846827a245b89c10fc7d3f11612`.
  The audit constructs `CheckedResults` as a conjunction of its 96 roots.
  The replay count of 65,754 covers this export's dependencies.
- [OddSpin](lean/odd-spin/VERIFICATION.txt) pins Lean 4.36.0
  (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and
  [Mathlib](lean/odd-spin/lake-manifest.json) at
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
  The release includes all local source modules for the 374 roots.
  The `compat/` subtree contains 405 upstream modules, 165 finite-game
  modules and two compatibility files. The [port notes](lean/odd-spin/compat/README.md)
  explain the [comparison script](lean/odd-spin/compat/port_diff.py) and
  the new uniform mass function.
- [Family 221](lean/family-221/OAI/Probability/DilutedSpin/Main.lean) contains
  the 405 files from [OpenAI's mathematics repository](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Probability/DilutedSpin)
  pinned by the [source manifest](lean/finite-game/tools/upstream.sha256).
  The [upstream license](lean/family-221/LICENSE) and
  [adaptation notice](lean/finite-game/Prescribed.lean) are included.
  The prescribed-tree implication is used independently of the interaction
  hypotheses in the upstream pressure theorem.

Check the pinned Family 221 files locally, without running a kernel.

```sh
(cd lean/family-221 && shasum -a 256 -c ../finite-game/tools/upstream.sha256)
```

### Optional local replay

Use disposable copies for these commands. The source archive includes
the project files, verification scripts and lock files. It does not bundle
toolchains, Mathlib build products or checker binaries. A fresh build
requires Elan, Git, Python 3, a shell, network access for missing toolchains,
dependencies and caches, and the checker tools described below.

For the [finite-game script](lean/finite-game/verify.sh), set `LEAN436_HOME`
to a Lean 4.36.0 prefix with its source tree, `bin/nanoda_bin` and
`bin/leanchecker`. The script compiles an export writer under 4.34.1 and
uses Lean4Lean revision `0048ed71e784ecb5344de3c056cc415e8564f016`.
The preseeded project directory supplies all the pinned OAI modules.

```sh
(
  set -eu
  export LEAN436_HOME
  test -n "$LEAN436_HOME"
  export ODDSPIN_BUILD="$(mktemp -d)"
  mkdir -p "$ODDSPIN_BUILD/project"
  cp -R lean/family-221/OAI "$ODDSPIN_BUILD/project/"
  lean/finite-game/verify.sh --cache --replay
)
```

The [OddSpin script](lean/odd-spin/verify.sh) uses `leanexport`,
`leanchecker`, `lean4lean` and `nanoda_bin` from the Lean 4.36.0
toolchain's `bin` directory. The two scripts support omitting `--replay`
to stop after building and auditing the Lean declarations.

```sh
(
  set -eu
  work=$(mktemp -d)
  cp -R lean/odd-spin "$work/project"
  cd "$work/project"
  ./verify.sh --cache --replay
)
```


To replay only Corollary 1.1, run the following in a disposable copy
of `lean/odd-spin/` with the same tools. Add `--cache` before
`--corollary` for a fresh Mathlib installation.

```sh
./verify.sh --corollary
```

This command builds `OddSpin.Separation` and exports just
`OddSpin.Statement.corollary_one_one` with its dependencies.
[The inspection script](lean/odd-spin/tools/corollary.py) reads the
Lean export format 3.1.0, lists proof steps found in that file and checks
its axiom list. The leanchecker, Lean4Lean and Nanoda runs each read the
same unmodified file. The shell script prints its SHA-256 digest and
removes the temporary export on exit. Checker counts and binary hashes
refer to the recorded environment. The two 4.36.0 runs and the original
4.34.1 record are included in [VERIFICATION.txt](VERIFICATION.txt).

## Citation and rights

Amund S. Erichsen, *Cavity fixed points and the Mézard–Parisi formula for diluted spin glasses*, preprint, version 1.0.0, December 2026.
[doi:10.5281/zenodo.25421389](https://doi.org/10.5281/zenodo.25421389) · [GitHub release](https://github.com/aserich/math/releases/tag/odd-spin-v1.0.0)

Copyright © 2026 Amund S. Erichsen. All rights reserved in the manuscript and LaTeX sources.

The files under [lean/family-221](lean/family-221/) come unchanged from
[OpenAI's mathematics repository](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Probability/DilutedSpin).
The files under [lean/odd-spin/compat/OAI](lean/odd-spin/compat/OAI/) are ports of them, and the files
marked "Adapted from OpenAI" are derived from them. All of these are © OpenAI and contributors
and licensed under Apache 2.0, with changes noted in each file. See the LICENSE files in
[lean/family-221](lean/family-221/LICENSE), [lean/finite-game](lean/finite-game/LICENSE) and
[lean/odd-spin/compat](lean/odd-spin/compat/LICENSE).

The [MIT license](LICENSE-MIT.txt) applies to the author's other Lean source files,
Python scripts and shell scripts. Other third-party dependencies retain their own licenses.
