# Gaussian matching benchmark methods

The [design](PLAN.md) was fixed before the study draws. The input to each LP is three observed score tables and a known signal energy. No method is supplied the generating permutations. All permutations are used for evaluation. [run.json](results/run.json) records the generator seed, software versions and source hashes.

## Population and finite samples

For each object $i$ and feature $\ell$, the three observations are

$$
Y^a_{i\ell}=\sqrt{\rho}Z_{i\ell}+\sqrt{1-\rho}E^a_{i\ell}.
$$

Every latent normal and noise is independent and standard normal. Each list has a fresh random row order. The design has identity within-view covariance and known cross-blocks $\rho I$. There are no missing rows, extra rows, or unknown column permutations. The weak-signal grid uses $d=\lceil 128(\log n)^3\rceil$, $\rho=\sqrt{b\log(n)/d}$ and three lists. The main dimension choices at 8, 16 and 32 rows are 1,151, 2,729 and 5,329. The design parameter $b$ and the **exact** normalized Gaussian cut information differ at finite sizes. From the equicorrelation determinant the latter is

$$
\frac{I_*}{\log n}=-\frac{d}{2\log n}\log\left(1-\frac{2\rho^2}{1+\rho}\right).
$$

The main nine comparison cells use $b=2.2,2.5,2.8$. Each has $2<I_*/\log n<3$. The independent $d=n$ study uses the same $b=2.5$ at a very different correlation. The nulls replace the entire sample with independent normal lists while continuing to use the nominal parameters for scoring. This keeps the latent reference correspondence independent of any estimator. Its expected planted mass per object is $1/n^2$ for any feasible answer, and an arbitrary complete guess has probability $1/(n!)^2$ of matching every row under this null. A method may return a unique optimum even on pure noise.

## Algorithms

We use the Gaussian formulation in [Wang and Hu, Sections 2 and 3](https://arxiv.org/pdf/2611.32892v1#page=5) and their [ordinary LP in Appendix P.3](https://arxiv.org/pdf/2611.32892v1#page=128). Each trial computes $s_{ab}(i,j)=\rho (Y_i^a)^T Y_j^b$, and $A=d\rho^2$. Each objective sums the three pair scores in a candidate tuple. The ordinary LP uses the raw scores. The transformed LP first applies

$$
F_A(s)=\max\{0,\ s/2-A/8,\ 2s/3-2A/9\}.
$$

Both LPs allow every nonnegative real tuple mass with each observed row used to total mass one. The constraints have $n^3$ variables, $3n$ equations and $3n^3$ nonzero coefficients. These are the ordinary three-view constraints, without the extra partition variables used by the separate many-view theorem. The objective is evaluated from the binary64 pair tables and energy. This experiment does not test the separate quantized integer input scheme in the formal project.

The pairwise baseline maximizes the assignment scores of views 1–2 and 1–3 separately by linear sum assignment. Layered screening follows [Theorem 17](https://arxiv.org/pdf/2611.32892v1#page=17) and [Appendix G.1](https://arxiv.org/pdf/2611.32892v1#page=93) with $m=K=3$. We set $\alpha=(2/3+b/2)/2$, use the two anchor lists with cap $\lceil n^{1/3}\rceil$, test the four nontrivial partitions of a triple, take unused passing tuples in lexicographic order and complete in index order. The two-row prefix count has cap $2n^{4/3}$. This uses a dense Boolean array to enumerate extensions at these sizes. That decoder targets almost-exact recovery. We also report mean whole-tuple overlap to give it an appropriate comparison metric.

The likelihood ratio against independent singleton rows uses the sum of the $s$ values, denoted by $T_m$, and the sum of squared row norms $N_m$. For the two and three view cases the respective log ratios are

$$
L_2=-\tfrac d2\log(1-\rho^2)+\frac{T_2-\rho^2 N_2/2}{1-\rho^2},
\qquad L_3=-\tfrac d2\big[2\log(1-\rho)+\log(1+2\rho)\big]
 + \frac{T_3-\rho^2 N_3}{(1-\rho)(1+2\rho)} .
$$

For a two-block split of three views, the test statistic is $L_3-L_2$ for the pair kept together. All four thresholds are the number of separated pairs times $\alpha\log n$.

### Diagnostic using the hidden matching

Only after fitting, assign each row half the sum of the two ordinary planted pair scores incident to it. Check whether the sum of these three row prices covers the ordinary score of every competing tuple. A positive minimum slack certifies the truth as the unique LP solution. A negative one only rules out these particular prices, as in [Proposition 22(b)](https://arxiv.org/pdf/2611.32892v1#page=20). A minimum absolute distance from zero below $10^{-9}$ would stop that trial for review. The diagnostic uses the planted correspondence and cannot be deployed as a blind matching method.

## Numerical verification

The solver starts with all columns for $n=8$. At larger sizes it takes the top 12 columns incident to each displayed row and adds the full index-diagonal matching as an initial feasible solution. It solves a restricted LP with HiGHS dual simplex, evaluates reduced costs on **all** $n^3$ columns, adds violations and falls back to the full matrix after four rounds when needed. The diagonal initialization assumes no information about the orders. Each individual HiGHS call is limited to 20 seconds, with presolve disabled, one thread and primal and dual feasibility tolerances $10^{-9}$. A second LP on perturbed weights can supply a strict dual witness. The certificate always checks the original weights.

For a returned support $S$ reconstruct the positive coefficients as rationals and verify all row sums in integers. Let $B$ be the incidence matrix restricted to $S$, transposed. Its rows correspond to used triples. We verify that it admits a right inverse with a bounded maximum absolute row sum $C$. For integral outputs, anchor incidences give $C=1$. Otherwise we propose an integer matrix $R$ near $2^{24} B^T(BB^T)^{-1}$ and check $\|2^{24}I-BR\|_\infty<2^{24}$ in integers. A geometric series bound gives

$$
C = \frac{\|R\|_\infty}{2^{24}-\|2^{24}I-BR\|_\infty}.
$$

This proves independence of the support columns. We round each pair score, energy and proposed row price to a $2^{-40}$ grid. Compute the LP slack from these numbers in integer units of $1/(72\cdot 2^{40})$. The three transformed affine numerators per pair are $0$, $36s-9A$ and $48s-16A$ on grid integers. For the ordinary score the numerator is $72s$. The maximum rounding error in a full tuple score is 108 integer units for either objective. Treat the rounded prices as exact candidates. For maximum absolute on-support slack $r$ and minimum off-support slack $m$, the strictness test is

$$
m-108 > 3C(r+108).
$$

Indeed, one can adjust every price by at most $C(r+108)$ to make the used triples tight. Every other triple remains strictly covered. Independence of the support then implies uniqueness, including over fractional plans. The comparison uses integers before conversion of the resulting margin to a reported float. Guards reject large prices or scores outside the safe range.

If a different feasible plan has exactly the same objective as the candidate, the fallback compares it to the truth with exact rational arithmetic. The status **tied_truth** means an explicit different feasible plan equals the planted objective. **beaten_truth** means an explicit feasible plan scores strictly above it. Either one definitively rules out unique planted optimality. We do not assert uniqueness or exact optimality of every tied candidate. A positive certificate verifies the optimizer for the supplied scores, independently of whether it equals the true correspondence. No solver output is counted as an exact success without both checks.

## Statistics and reproduction

In each trial let $D$ be the transformed success indicator minus the ordinary indicator. For stratum $h$ report $\bar D_h$ and two discordance counts. For nine equal main strata the primary estimate is $\sum_h\bar D_h/9$, with estimated variance $\sum_h s_h^2/(81N_h)$ using the sample variance $s_h^2$ of the **paired** differences. The primary interval uses the normal approximation. For each cell, the exact two-sided test conditions on the number of discordances, and Holm correction covers all 15 main cells. The cell intervals for differences use the union bound on the two exact binomial intervals specified in [the plan](PLAN.md). Those intervals are pointwise. Marginal recovery intervals use the Wilson score method. All analyses use the full preassigned denominators.

The primary analysis is in [analyze.py](analyze.py). The [extra integer diagnostic](DIAGNOSTIC.md) was designed after seeing early data. For those diagnostic cases [integer_check.py](integer_check.py) branches on fractional triples. Each node includes or excludes a triple, covering all integral plans. An incumbent is obtained without the planted labels. Subtract a small dyadic amount $\tau$ from each incumbent column and compute a dual bound over all allowed triples. A uniform increase of first-list prices repairs any remaining slack deficit, including the rounding bound above. Each different matching uses at most $n-1$ incumbent columns. Adding $(n-1)\tau$ to the dual bound therefore bounds every alternative. If that bound is strictly below the incumbent's conservatively rounded value, discard the node. A new incumbent must beat the prior one even after rounding allowances.

[validate.py](validate.py) independently rebuilds the first and last trial in each cell, constructs the full matrix from Kronecker products and uses HiGHS interior point. It compares objective differences for every check and true mass where uniqueness was certified. [verify_examples.py](verify_examples.py) validates selected examples using exact fractions in the Python standard library. The latter needs no optimization library.

## Relation to the Gaussian theory

The experiment tests three whitened lists with the same number of features and the same scalar cross-correlation. It uses the ordinary row-sum formulation. The mathematical result for fixed positive information margins concerns a sequence of problems as $n$ tends to infinity and the whitened covariance approaches the identity. The [source paper's computational question](https://arxiv.org/pdf/2611.32892v1#page=25) concerns an algorithmic guarantee. A finite grid alone cannot determine either LP's threshold.

Three further distinctions matter for review.

- The Lean theorem starts with centered, whitened or near-identity Gaussian coordinates. If the raw covariance is $\Sigma$, whitening the cross-covariance gives $\Sigma_{aa}^{-1/2}\Sigma_{ab}\Sigma_{bb}^{-1/2}$. Applying both coordinate transforms to the bilinear score results in the raw-coordinate weight $\Sigma_{aa}^{-1}\Sigma_{ab}\Sigma_{bb}^{-1}$. All within-view blocks in the experiment are identity, so no numerical whitening is needed.
- The general partition LP in the formal proof has $O_K(n^K)$ variables and equations and at most $O_K(n^{2K})$ direct matrix entries. A separate formulation using partial marginals gives a sparse representation in the prose argument. Neither formulation is needed for this three-list study. The polynomial-time conclusion for a rational LP uses external LP theory. Timings here concern the actual floating-point implementation with subsequent checks.
- The theorem targets success for every row ordering simultaneously with high probability. This Monte Carlo experiment samples one independent ordering per trial. It makes no claim for the critical window, general cross-covariances, unknown population parameters or growing numbers of views.
