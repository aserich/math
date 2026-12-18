# Fixed-point selection for the Bethe free energy in sparse inference

Amund S. Erichsen · [amund.s.erichsen@proton.me](mailto:amund.s.erichsen@proton.me)

[Paper](selection.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25385661) · [BibTeX](citation.bib) · [LaTeX](tex/selection.tex) · [Proof index](lean/INDEX.tsv) · [Verification record](VERIFICATION.txt) · [Checksums](SHA256SUMS)

Which belief-propagation fixed point gives the graph limit? **Theorem 1** selects the largest Bethe entropy among fixed points. **Theorem 4** shows why the constraint matters. With just two equal assortative communities, the unrestricted likelihood functional can exceed the true value. **Proposition 19** shows why comparing only the two extreme iterations can also fail.

The selection formula determines the value. In a model with exact color symmetry, one-site posteriors can remain uniform even when relative labels can be inferred. The manuscript contains a complete written proof and does not rely on any companion paper.

## Reading the paper

- [Page 2](selection.pdf#page=2) gives Theorems 1 and 4, the Bernoulli block model in Corollary 2 and the detection and weak-recovery threshold in Corollary 3. [Page 3](selection.pdf#page=3) explains the two proof ideas.
- [§2.1](selection.pdf#page=4) proves Corollary 2. [Theorem 5 in §2.5](selection.pdf#page=6) allows a finite Borel measure of side observations and gives the convergence assumed in the binary model of Dominguez and Mourrat.
- [Lemma 8](selection.pdf#page=9) gives Blackwell-ordered ascent for the lower bound. [Lemma 16](selection.pdf#page=18) gives the centered test for the upper bound. [§8.1](selection.pdf#page=20) recovers the convex case. [§8.2](selection.pdf#page=21) computes the entropy for a rate table that forbids edges across colors.
- [Theorem 18](selection.pdf#page=22) first [compares all one-site probes](selection.pdf#page=22), then [relates uniqueness to differentiability in the symmetric model](selection.pdf#page=22).
- [§9.3](selection.pdf#page=23) proves Corollary 3 for every fixed q ≥ 2 and nonzero contrast −1/(q−1) < λ < 1. Below the threshold the graph law is mutually contiguous with the matching Erdős–Rényi law and weak recovery is impossible. Above it, consistent detection and weak recovery hold along the full sequence. The corollary leaves equality open.
- [§10.1](selection.pdf#page=25) proves Theorem 4. [§10.2](selection.pdf#page=27) explains Proposition 19. §10.3 closes with limitations and open questions.
- The appendices give [the binary normalization](selection.pdf#page=27), [the estimates for Proposition 19](selection.pdf#page=29) and [the scope of formal verification](selection.pdf#page=31), including the result-by-result table and 16 Lean signatures.

## Where to start in the code

- [Fixed laws and Poisson likelihood](lean/Selection/Statement.lean), [entropy formula](lean/Selection/EntropyStatement.lean) and [independent count observations](lean/CountLaw.lean)
- [Bernoulli graph](lean/BernLimit.lean), [general side observations](lean/SideLimit.lean) and [binary normalization](lean/BinaryShift.lean)
- [Detection and weak recovery](lean/Selection/Detection.lean), [stated Mossel–Sly–Sohn input](lean/Selection/GraphThreshold.lean) and [marked experiments](lean/MarkedLimit.lean)
- [Selection among ties](lean/Optimizers/Statement.lean), [two extreme starts](lean/Extremes/Statement.lean) and [two-community counterexample](lean/Dilute/Statement.lean)
- [Traceability](#traceability) · [Reproduction](#reproduction)

### Dictionary for the statement layer

| Manuscript | Lean |
| --- | --- |
| Prior and trial law | `Prob Q` is a point in the probability simplex on the finite label type `Q`. `Law Q` is a probability measure on that simplex. The internal names [`Dist` and `Trial`](lean/Selection/Spec.lean#L22) refer to the same types. |
| One-site experiment | [`poisson`](lean/Selection/Statement.lean#L23) sums over all ordered lists of marks with the reference Poisson weights. The exponential inside the series accounts for absent marks. [`test`](lean/Selection/Statement.lean#L30) normalizes the label weights, evaluates a posterior statistic and weights its value by the total mass. A zero total contributes zero. |
| Fixed-point condition | [`inbox` and `fixed`](lean/Selection/Statement.lean#L45) give the slot measure and equality of the updated law on every continuous test, together with the prior mean condition. The unused draw at the root position integrates to one. |
| Entropy in nats | [`correlation` and `loss`](lean/Selection/EntropyStatement.lean#L16) give total correlation and its weighting by the mark intensity. `uncertainty` subtracts the mean cost of the marks from the site entropy. `conditional` averages posterior entropy for all ordered tuples with replacement, divided by the vertex count. |
| Count law | [`law`](lean/CountLaw.lean#L8) is the product of Mathlib Poisson measures conditional on the labels. For total count `m`, the multiplicity of a count vector in the series is `m! / ∏ m_I!`. The count proof matches this series to the expected posterior entropy and subtracts it from the entropy of the independent prior. |
| Bernoulli edges | [`Pair`](lean/Selection/GraphPairs.lean#L12) indexes unordered distinct pairs by `i < j`. [`bern`](lean/BernHybrid.lean#L53) averages over binary outcomes with the product weights. [`simpleInfo`](lean/BernLimit.lean#L12) uses the rate matrix divided by `n`, which lies in the probability range for all sufficiently large `n`. |
| Side observations and the value | [`full`](lean/Selection/Sites.lean#L14) adds the exposure at each vertex. [`free`](lean/Selection/Empirical.lean#L47) gives total marginal divergence. The rate functional represents integration on continuous tests on the bounded likelihood box. [`response` and `value`](lean/Selection/Messages.lean#L88) are the update and the likelihood functional. [`Optimum`](lean/Selection/Maximum.lean#L48) requires attainment and domination of every fixed law. |

<details>
<summary>Exact Lean declarations for Theorems 1 and 5, Corollary 2 and the Poisson count identity</summary>

These are verbatim source excerpts with the local binders and proof terms. Each link opens the module with its imports and any intervening lemmas. Use the complete modules to compile the proofs.

**[Selection.Statement](lean/Selection/Statement.lean)** defines `fixed`, the one-site posterior tests and the likelihood functional.

```lean
module
public import Selection.Nonnegative

@[expose] public section
namespace Selection.Statement
open Real MeasureTheory Filter Topology
noncomputable section

set_option linter.deprecated false in
abbrev Prob (X : Type) [Fintype X] := ↥(stdSimplex ℝ X)
abbrev Law (X : Type) [Fintype X] := ProbabilityMeasure (Prob X)
abbrev Intensity (X : Type) := ((X → ℝ) → ℝ) → ℝ

/-- Integrate a list of independent draws against E, with no normalization. -/
def draws {X : Type} (E : (X → ℝ) → ℝ) : (m : ℕ) → ((Fin m → X) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | m+1, f => E fun x => draws E m (fun w => f (Fin.cons x w))

variable {X Q : Type} [Fintype X] [Fintype Q] {k : ℕ}

/-- Poisson reference expectation. Each event v contributes likelihood v(x).
    The exponential inside the series accounts for absent events. -/
def poisson (p : X → ℝ) (L : Intensity X) (F : (X → ℝ) → ℝ) :=
  exp (-L (fun _ => 1)) * ∑' m : ℕ, (draws L m fun w => F fun x =>
    p x * exp (L fun v => 1 - v x) * ∏ j, w j x) / (m.factorial : ℝ)

def info (u : X → ℝ) := (∑ x, u x) * log (∑ x, u x)

/-- A posterior test weighted by total likelihood. At zero its value is zero. -/
def test (p : Prob Q) (f : Prob Q → ℝ) (w : Q → ℝ) : ℝ := by
  classical
  let u := fun c => max (w c) 0
  let r : Prob Q := if h : 0 < ∑ c, u c ∧ ∀ c, 0 ≤ u c then
    ⟨fun c => u c / ∑ i, u i, fun c => div_nonneg (h.2 c) h.1.le,
     by rw [← Finset.sum_div]; exact div_self h.1.ne'⟩ else p
  exact (∑ c, u c) * f r

def mean (μ : Law Q) (f : Prob Q → ℝ) := ∫ x, f x ∂(μ : Measure (Prob Q))
def extend (W : (Fin k → Q) → ℝ) (u : Fin k → Prob Q) :=
  ∑ z : Fin k → Q, (∏ j, u j (z j)) * W z
def dirac (c : Q) : Prob Q := by
  classical
  exact ⟨fun i => if c = i then 1 else 0, by intro i; by_cases h : c = i <;> simp [h], by simp⟩

def inbox (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Law Q) : Intensity Q :=
  fun f => t * ∑ j : Fin k, draws (mean μ) k fun u =>
    f fun c => extend W (Function.update u j (dirac c))

def fixed (p : Prob Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Law Q) :=
  (∀ c, mean μ (fun x => x c) = p c) ∧ ∀ f : Prob Q → ℝ, Continuous f →
    mean μ f = poisson p (inbox W t μ) (test p f)

def J (p : Prob Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Law Q) :=
  poisson p (inbox W t μ) info - ((k:ℝ)-1)*t *
    draws (mean μ) k (fun u => let x := extend W u; x * log x - x + 1)

/-- Independent labels and all ordered k-tuples, with replacement. -/
def graph (p : Prob Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (n : ℕ) :=
  poisson (fun z : Fin n → Q => ∏ i, p (z i))
    (fun f => ((Fintype.card (Fin n):ℝ)*t / (Fintype.card (Fin n):ℝ)^k) *
      ∑ i : Fin k → Fin n, f fun z => W (z ∘ i)) info / n
```

**[Selection.Statement](lean/Selection/EntropyStatement.lean)** defines `uncertainty` and `conditional` and proves `conditional_selection`.

```lean
module
public import Selection.Convergence
public import Selection.EntropyLimit

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

namespace Statement

variable {X Q : Type} [Fintype X] [Fintype Q] {k : ℕ}

def shannon (p : Prob X) := -∑ i, p i * log (p i)

def correlation (q : Prob (Fin k → Q)) : ℝ := by
  classical
  exact (∑ i : Fin k, -∑ x : Q,
    let a := ∑ z : Fin k → Q, q z * (if z i = x then 1 else 0)
    a * log a) - shannon q

def loss (W : (Fin k → Q) → ℝ) (u : Fin k → Prob Q) :=
  let p : Prob (Fin k → Q) := ⟨fun z => ∏ i, u i (z i),
    fun z => Finset.prod_nonneg (fun i _ => (u i).2.1 _),
    by rw [← Fintype.prod_sum]; simp⟩
  test p correlation (fun z => p z * W z)

/-- Site uncertainty minus the expected dependence created at the factors. -/
def uncertainty (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Law Q) :=
  mean μ shannon - t * draws (mean μ) k (loss W)

def conditional (p : Prob Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (n : ℕ) :=
  let r : Prob (Fin n → Q) := ⟨fun z => ∏ i, p (z i),
    fun z => Finset.prod_nonneg (fun _ _ => p.2.1 _),
    by rw [← Fintype.prod_sum]; simp⟩
  poisson r (fun f => ((Fintype.card (Fin n):ℝ)*t / (Fintype.card (Fin n):ℝ)^k) *
    ∑ i : Fin k → Fin n, f fun z => W (z ∘ i)) (test r shannon) / n

theorem loss_eq {W : (Fin k → Q) → ℝ} (h : 0 ≤ W) : loss W = dependence W := by
  funext u
  change weighted (joint u) totalCorrelation ((joint u : (Fin k → Q) → ℝ) * W) = _
  rw [weighted_eq _ _ (mul_nonneg (joint u).nn h)]
  rfl

theorem conditional_eq (p : Prob Q) {W : (Fin k → Q) → ℝ} (h : 0 ≤ W)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    conditional p W t n = graphEntropy p W t n := by
  obtain ⟨_,hb,hw⟩ := finite_cap W h
  rw [graphEntropy,(graph_valid (V := Fin n) hb hw ht).update_test _ entropy_ct]
  unfold conditional poisson
  simp only [draws_eq]
  rfl

/-- The full entropy statement. See Statement.lean for the observation law,
    fixed point and averaging conventions. -/
theorem conditional_selection (p : Prob Q) (W : (Fin k → Q) → ℝ) (t : ℝ)
    (hW : ∀ z, 0 ≤ W z) (ht : 0 ≤ t) :
    ∃ μ : Law Q, fixed p W t μ ∧
      (∀ ν : Law Q, fixed p W t ν → uncertainty W t ν ≤ uncertainty W t μ) ∧
      Tendsto (conditional p W t) atTop (𝓝 (uncertainty W t μ)) := by
  unfold fixed inbox poisson uncertainty
  simp only [draws_eq,loss_eq (W := W) hW]
  obtain ⟨ν,hf,hm,hl⟩ := entropy_limit p (W := W) hW ht
  refine ⟨ν,hf,hm,hl.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact (conditional_eq p (W := W) hW ht n).symm

end Statement

end
end Selection
```

**[Sparse.Counts](lean/CountLaw.lean)** gives the conditional product measure, posterior entropy and `information_limit`.

```lean
import CountSeries
open Selection Real Finset MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace Sparse.Counts
variable {S J : Type} [Fintype S] [Fintype J] {a b : ℝ}

/-- The conditional observation experiment, with coordinates indexed by ordered tuples. -/
def law (a : ℝ) (V : J → S → ℝ) (x : S) :=
  Measure.pi (fun i => poissonMeasure (a * V i x).toNNReal)
```

```lean
variable {Q : Type} [Fintype Q] {k : ℕ}

def joint (p : Selection.Dist Q) (W : Config Q k → ℝ) (t : ℝ) (n : ℕ) :=
  massAt (iid p n) ((n:ℝ)*t/n^k) (fun i : Fin k → Fin n => fun z => W (z ∘ i))

def conditionalEntropy (p : Selection.Dist Q) (W : Config Q k → ℝ) (t : ℝ) (n : ℕ) :=
  ∑' y, total (joint p W t n y) * entropy (posterior (iid p n) (joint p W t n y))

def mutualInformation (p : Selection.Dist Q) (W : Config Q k → ℝ) (t : ℝ) (n : ℕ) :=
  entropy (iid p n) - conditionalEntropy p W t n

theorem series_bridge (p : Selection.Dist Q) {W : Config Q k → ℝ} (hw : 0 ≤ W)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    conditionalEntropy p W t n / n = Statement.conditional p W t n ∧
    mutualInformation p W t n / n = entropy p - Statement.conditional p W t n := by
  obtain ⟨b,hb,hv⟩ := finite_cap W hw
  have h := count_entropy (iid p n) (by positivity : 0 ≤ (n:ℝ)*t/n^k) hb
    (fun i : Fin k → Fin n => fun z => W (z ∘ i)) (fun _ i => hv _)
  have he : (∑ i : Fin k → Fin n, ((n:ℝ)*t/n^k) • point (fun z : Config Q n => W (z ∘ i))) =
      graphRate W t := by
    funext f
    simp [graphRate,point,mul_sum]
  have hid : conditionalEntropy p W t n / n = Statement.conditional p W t n := by
    rw [Statement.conditional_eq p hw ht,graphEntropy,← he,← h.tsum_eq]
    rfl
  have hi : entropy (iid p n) = n * entropy p := by
    simpa using! entropy_joint (fun _ : Fin n => p)
  exact ⟨hid,by rw [mutualInformation,sub_div,hid,hi,mul_div_cancel_left₀ _ (cast_pos n).ne']⟩

theorem information_limit (p : Selection.Dist Q) (W : Config Q k → ℝ) (t : ℝ)
    (hw : 0 ≤ W) (ht : 0 ≤ t) :
    ∃ μ, Statement.fixed p W t μ ∧
      (∀ ν, Statement.fixed p W t ν → Statement.uncertainty W t ν ≤ Statement.uncertainty W t μ) ∧
      Tendsto (fun n : ℕ => mutualInformation p W t n / n) atTop
        (𝓝 (entropy p - Statement.uncertainty W t μ)) := by
  obtain ⟨μ,hf,hm,hl⟩ := Statement.conditional_selection p W t hw ht
  refine ⟨μ,hf,hm,(tendsto_const_nhds.sub hl).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact (series_bridge p hw ht n).2.symm
end Sparse.Counts
```

**[Sparse.Edges](lean/BernLimit.lean)** defines the Bernoulli information and proves `bernoulli_sbm`.

```lean
import BernMerge
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.Edges
variable {Q : Type} [Fintype Q] (p : Selection.Dist Q) (A : Q → Q → ℝ)

/-- The edge probability in this finite product is A(x_i,x_j)/n.
    Only sufficiently large n are used, so this is in [0,1]. -/
def simpleEntropy (n : ℕ) :=
  bern (iid p n) (iid p n) (fun i : Pair n => (n:ℝ)⁻¹ • edge A i)

def simpleInfo (n : ℕ) := entropy (iid p n) - simpleEntropy p A n
```

```lean
theorem bernoulli_sbm (hs : ∀ i j, A i j = A j i) (ha : ∀ i j, 0 ≤ A i j) :
    ∃ μ, Statement.fixed p (table A) (1/2) μ ∧
      (∀ ν, Statement.fixed p (table A) (1/2) ν →
        Statement.uncertainty (table A) (1/2) ν ≤ Statement.uncertainty (table A) (1/2) μ) ∧
      Tendsto (fun n : ℕ => simpleInfo p A n / n) atTop
        (𝓝 (entropy p - Statement.uncertainty (table A) (1/2) μ)) := by
  obtain ⟨μ,hf,hm,hl⟩ := Statement.conditional_selection p (table A) (1/2) (fun z => ha _ _) (by norm_num)
  have h := hl.sub (entropy_transfer p A hs ha)
  rw [sub_zero] at h
  refine ⟨μ,hf,hm,(tendsto_const_nhds.sub h).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hi : entropy (iid p n) = n * entropy p := by
    simpa using! entropy_joint (fun _ : Fin n => p)
  rw [simpleInfo,sub_div,hi,mul_div_cancel_left₀ _ (by positivity),sub_sub_cancel]
end Sparse.Edges
```

**[Sparse.Side](lean/SideLimit.lean)** proves `borel` for any finite measure on the box. Its `L` is the exposure functional. The manuscript uses the letter `L` in Section 5 for the grid length.

```lean
import SideUpper
import SideBorel
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section
namespace Sparse.Side
variable {Q : Type} [Fintype Q] {n k : ℕ} {a b s t c ε : ℝ} {p : Selection.Dist Q}
    {W : (Fin k → Q) → ℝ} {X : Rate Q}
```

```lean
/-- A finite Borel base intensity on the entire likelihood box. The first
    equality specifies the rate on all continuous tests, including its mass. -/
theorem borel (hb : 1 < b) (ξ : Measure (box Q 0 b)) [IsFiniteMeasure ξ]
    (hw : ∀ i, W i ∈ Set.Icc 0 b) (hk : 1 ≤ k) (p : Selection.Dist Q) (ht : 0 ≤ t) :
    ∃ (L : Rate Q) (c : ℝ), Valid L b ∧
        (∀ f, Continuous f → L f = ∫ v, f v.val ∂ξ) ∧ Optimum p W t L c ∧
        Tendsto (fun n : ℕ => free p n W t L / n) atTop (𝓝 c) := by
  obtain ⟨L,hL,hξ⟩ := represent hb.le ξ
  obtain ⟨c,ho,hl⟩ := exposure hL hw hk p ht
  exact ⟨L,c,hL,hξ,ho,hl⟩
end Sparse.Side
```

</details>

<details>
<summary>Two unconditional results with alternative proofs in Appendix C.2</summary>

[Sparse.SBM.above_onset](lean/Selection/Onset.lean)

```lean
theorem above_onset (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (θ d : ℝ) (h : Parameters Q θ) (hd : critical Q θ < d) :
    positiveFixed Q θ d ∧ Recovery Q θ d ∧
      Detection (graphLaw Q θ d) (nullLaw d)
```

[Sparse.Potts.component_entropy](lean/Selection/Components.lean)

```lean
theorem component_entropy (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (d : ℝ) (hd : 0 ≤ d) :
    let W := fun z : Fin 2 → Q => if z 0 = z 1 then (Fintype.card Q : ℝ) else 0
    ∃ r ∈ Set.Icc (0:ℝ) 1, r = 1 - exp (-(d*r)) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, x = 1 - exp (-(d*x)) → x ≤ r) ∧
      Tendsto (Statement.conditional (Dist.uniform Q) W (d/2)) atTop
        (𝓝 (log (Fintype.card Q) * (1-r) * (1-d/2*(1-r))))
```

The [alternative proofs](selection.pdf#page=33) use Poisson superposition for monotonicity and vanishing side information for the exact entropy of the equality model. The latter covers all nonnegative degrees and includes the choice of the largest root.

</details>

<details>
<summary>Corollary 3 and the precise external input</summary>

The input from [Mossel, Sly and Sohn, Theorem 1.1](https://arxiv.org/pdf/2406.15957v2#page=3) is a proposition about a specified Bernoulli channel. The [critical degree used there](lean/Selection/GraphRecovery.lean) is defined by a limsup of class-normalized expected agreement. [The channel](lean/Selection/SymmetricGraph.lean) uses one unordered pair per edge. The graph limit and full-sequence success at every degree strictly above the variational onset are proved without the external input. The formal theorem identifying the threshold takes that input explicitly. Section 9.3 thins Bernoulli edges. The certificate uses independent Poisson increments and proves that the defining set is nonempty. The impossibility and contiguity conclusions rely on the cited theorem. Both the update and the value use the mean-one table at time d/2.

```lean
def MosselSlySohn (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d →
    (d < mssThreshold Q θ →
      Contiguous (graphLaw Q θ d) (nullLaw d) ∧
      Tendsto (fun n => information Q θ d n / (n:ℝ)) atTop (𝓝 (d/2*oneEdge Q θ))) ∧
    (mssThreshold Q θ < d →
      liminf (fun n => information Q θ d n / (n:ℝ)) atTop < d/2*oneEdge Q θ)
```

[Conclusion of Corollary 3](lean/Selection/Detection.lean)

```lean
/-- Selection, Corollary 3. A conditional theorem with precisely the external
input of Section 9.3 as a proposition argument. -/
theorem threshold (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ : ℝ)
    (hq : 2 ≤ Fintype.card Q) (hl : -1 / ((Fintype.card Q:ℝ)-1) < θ)
    (hu : θ < 1) (hz : θ ≠ 0) (external : MosselSlySohn Q θ) :
    critical Q θ = mssThreshold Q θ ∧
    (∀ d, 0 ≤ d → d < critical Q θ → NoRecovery Q θ d ∧
      Contiguous (graphLaw Q θ d) (nullLaw d) ∧ ¬ Detection (graphLaw Q θ d) (nullLaw d)) ∧
    (∀ d, critical Q θ < d → Recovery Q θ d ∧ Detection (graphLaw Q θ d) (nullLaw d))
```

For the uniqueness and invariant-trial remarks, [the binary theorem](lean/Selection/BinaryUniqueness.lean) and [the multicolor theorem](lean/Selection/MulticolorGap.lean) specify the extra Kesten–Stigum threshold assumption from Corollary 1.4 of the same reference. The binary argument also uses [uniqueness of nontrivial broadcast laws](lean/Dilute/Tree.lean) from Yu and Polyanskiy, Corollary 3. No external theorem is a kernel axiom.

</details>

## Traceability

Numbers follow [this PDF](selection.pdf). The [index](lean/INDEX.tsv) lists all 1,034 exported roots and their Lean-reported source ranges. Links below point directly to declarations, skipping docstrings. Two comments in the frozen sources use earlier equation numbers. The variance bound in MarkVariance is (21) and the joint test bound in TransportBound is (32). Each link points to a formal statement or a step used in its proof. The code sometimes obtains the same conclusion by a different estimate.

| Paper result or step | Lean declarations and scope |
| --- | --- |
| Theorem 1 · Conditional entropy (2) | [`Selection.Statement.conditional_selection`](lean/Selection/EntropyStatement.lean#L56), [`Selection.entropy_limit`](lean/Selection/EntropyLimit.lean#L78), [`Selection.graph_entropy_eq`](lean/Selection/EntropyLimit.lean#L67) |
| §1 · Poisson count law (1) and mutual information | [`Sparse.Counts.coordinates`](lean/CountLaw.lean#L12), [`Sparse.Counts.count_entropy`](lean/CountLaw.lean#L23), [`Sparse.Counts.series_bridge`](lean/CountLaw.lean#L60), [`Sparse.Counts.information_limit`](lean/CountLaw.lean#L78). For the graph without side observations. |
| Corollary 2 · Unordered Bernoulli pairs (§2.1) | [`Sparse.Edges.merge`](lean/BernMerge.lean#L15), [`Sparse.Edges.coupling_laws`](lean/BernCoupling.lean#L11), [`Sparse.Edges.coupling_distance`](lean/BernCoupling.lean#L31), [`Sparse.Edges.entropy_transfer`](lean/BernLimit.lean#L72), [`Sparse.Edges.bernoulli_sbm`](lean/BernLimit.lean#L90). The limiting proof replaces one edge at a time. |
| §2.1 · Entropy cost of reversible edits | [`Sparse.Edits.list_entropy`](lean/Selection/EditCode.lean#L60), [`Sparse.Edits.reversible_script`](lean/Selection/EditLocations.lean#L50), [`Sparse.Edits.signed_comparison`](lean/Selection/EditLocations.lean#L60), [`Sparse.Edits.total_edits_bound`](lean/Selection/EditLocations.lean#L81), [`Sparse.Edits.negligible`](lean/Selection/EditLocations.lean#L96). The code allows arbitrary dependence on the hidden labels. |
| §8.2 · Entropy for equality constraints | [`Sparse.Potts.component_entropy`](lean/Selection/Components.lean#L51), [`Sparse.Potts.seed_unique`](lean/Selection/SeedOrder.lean#L62). The formal proof squeezes every fixed law between erasure laws, then removes the side information. The branching-process argument is a separate written proof. |
| §9.3 · Unconditional success | [`Sparse.SBM.above_onset`](lean/Selection/Onset.lean#L81), [`Sparse.SBM.divergence_mono`](lean/Selection/Onset.lean#L47). The formal proof uses Poisson superposition. |
| Corollary 3 · Detection and weak recovery (§9.3) | [`Sparse.SBM.threshold`](lean/Selection/Detection.lean#L61), [`Sparse.SBM.identify`](lean/Selection/GraphThreshold.lean#L69), [`Sparse.SBM.success`](lean/Selection/Detection.lean#L53). The first two take the [Mossel–Sly–Sohn input](lean/Selection/GraphThreshold.lean#L16) explicitly. No conclusion at equality. The third uses only positivity at one fixed law. |
| §9.3 · Bernoulli chain rule and limits | [`Sparse.SBM.mss_parameters`](lean/Selection/SymmetricGraph.lean#L40), [`Sparse.SBM.divergence_chain`](lean/Selection/BitDivergence.lean#L18), [`Sparse.SBM.bernoulli_chain`](lean/Selection/GraphInformation.lean#L26), [`Sparse.SBM.conditional_limit`](lean/Selection/GraphInformation.lean#L67), [`Sparse.SBM.information_formula`](lean/Selection/Detection.lean#L33), [`Sparse.SBM.divergence_limit`](lean/Selection/Detection.lean#L46) |
| §9.3 · Variance and consistent testing | [`Sparse.SBM.bit_variance`](lean/Selection/BitVariance.lean#L45), [`Sparse.SBM.efron_stein`](lean/Selection/BitVariance.lean#L95), [`Sparse.SBM.label_change`](lean/Selection/GraphDetection.lean#L20), [`Sparse.SBM.graph_variance`](lean/Selection/GraphDetection.lean#L59), [`Sparse.SBM.graph_detection`](lean/Selection/GraphDetection.lean#L83) |
| §9.3 · Recovery and normalization | [`Sparse.SBM.chi_bound`](lean/Selection/BitChi.lean#L127), [`Sparse.SBM.graph_chi`](lean/Selection/GraphRecovery.lean#L38), [`Sparse.SBM.anchored`](lean/Selection/BitAgreement.lean#L69), [`Sparse.SBM.posterior_agreement`](lean/Selection/BitAgreement.lean#L122), [`Sparse.SBM.advantage`](lean/Selection/GraphRecovery.lean#L44), [`Sparse.SBM.graph_recovery`](lean/Selection/GraphRecovery.lean#L76), [`Sparse.SBM.expected_bound`](lean/Selection/BitClasses.lean#L151), [`Sparse.SBM.below_recovery`](lean/Selection/GraphRecovery.lean#L104), [`Sparse.SBM.zero_degree`](lean/Selection/GraphRecovery.lean#L123) |
| Theorem 4 · Two equal assortative communities (§10.1) | [`Selection.Dilute.interval`](lean/Dilute/Statement.lean#L20), [`Selection.Dilute.sharp_witness`](lean/Dilute/Sharp.lean#L17), [`Sparse.Binary.quadratic_series`](lean/Selection/BinaryKernel.lean#L147), [`Sparse.Binary.symmetric_fixed`](lean/Selection/BinarySymmetry.lean#L58), [`Sparse.Binary.symmetric_maximum`](lean/Selection/BinarySymmetry.lean#L109). The explicit bound is 1.55 × 10⁻⁹. Symmetry here means invariance under sign reversal. |
| §2.3 · Terminal experiment and derivatives | [`Selection.Valid.update_bary`](lean/Selection/Channel.lean#L68), [`Selection.Varies.update_ct`](lean/Selection/Channel.lean#L87), [`Selection.Varies.cost_ct`](lean/Selection/Channel.lean#L82), [`Selection.Valid.cost_rate`](lean/Selection/Tower.lean#L55), [`Selection.Valid.cost_increment`](lean/Selection/Gain.lean#L91) |
| §2.4 · Convexity along rays | [`Selection.Valid.ray_convex`](lean/Selection/Variational.lean#L25), [`Selection.finite_time_convex`](lean/Selection/Variational.lean#L44), [`Selection.finite_exposure_convex`](lean/Selection/Variational.lean#L55) |
| Theorem 5 · Graph limit with zero base exposure | [`Selection.Statement.selection`](lean/Selection/Statement.lean#L64), [`Selection.positive_limit`](lean/Selection/Nonnegative.lean#L76), [`Selection.nonnegative_limit`](lean/Selection/Nonnegative.lean#L84). Includes vanishing interaction rates. |
| Theorem 5 · General exposure (9) | [`Sparse.Side.represent`](lean/SideBorel.lean#L45), [`Sparse.Side.exposure`](lean/SideLimit.lean#L79), [`Sparse.Side.borel`](lean/SideLimit.lean#L114), [`Sparse.Side.marked_limit`](lean/MarkedLimit.lean#L11) |
| §2 · Marked experiment and relative entropy | [`Sparse.Process.Realizes.observe_eq`](lean/Selection/MarkIntegral.lean#L142), [`Sparse.Process.Realizes.posterior_test`](lean/Selection/MarkDivergence.lean#L75), [`Sparse.Process.Realizes.divergence`](lean/Selection/MarkDivergence.lean#L68), [`Sparse.Process.Realizes.entropy_chain`](lean/Selection/MarkDivergence.lean#L86), [`Sparse.Process.Realizes.limits`](lean/Selection/MarkGraph.lean#L102) |
| §2.5 · Conversion between likelihood and entropy | [`Selection.dependence_eq`](lean/Selection/TotalCorrelation.lean#L78), [`Selection.Valid.cloud_entropy`](lean/Selection/CloudEntropy.lean#L47), [`Selection.fixed_entropy`](lean/Selection/EntropyLimit.lean#L26), [`Selection.trial_entropy`](lean/Selection/Variational.lean#L77) |
| Lemma 6 · Monotonicity of the update | [`Selection.Finer.update_le`](lean/Selection/Refine.lean#L103), [`Selection.Below.messages`](lean/Selection/Messages.lean#L76), [`Selection.Valid.below_add`](lean/Selection/Refine.lean#L109), [`Sparse.Process.tagging`](lean/Selection/Marking.lean#L44), [`Sparse.Process.marking`](lean/Selection/Marking.lean#L86), [`Sparse.Process.thinning`](lean/Selection/Thinning.lean#L83). Marking and thinning are expressed as identities of generating functionals. |
| Lemma 7 · Mixed difference and ordered convexity | [`Selection.mixedDetail_nonneg`](lean/Selection/Synergy.lean#L64), [`Selection.Finer.diff_convex`](lean/Selection/Gap.lean#L104), [`Selection.Ascending.jensen`](lean/Selection/OrderedJensen.lean#L70) |
| Lemma 8 · Ascent and attainment | [`Selection.Bethe.split`](lean/Selection/Principle.lean#L96), [`Selection.Bethe.information`](lean/Selection/Rebase.lean#L25), [`Selection.Bethe.step`](lean/Selection/Principle.lean#L105), [`Selection.Bethe.ascend`](lean/Selection/Principle.lean#L110), [`Selection.comparable_ascent`](lean/Selection/Ascent.lean#L61), [`Selection.comparable_fixed`](lean/Selection/Ascent.lean#L66), [`Selection.optimum_exists`](lean/Selection/Maximum.lean#L52) |
| Corollary 9 · Supporting inequalities | [`Selection.forward_support`](lean/Selection/Support.lean#L54), [`Selection.backward_support`](lean/Selection/Support.lean#L32), [`Selection.forward_slope`](lean/Selection/Slopes.lean#L53), [`Selection.backward_slope`](lean/Selection/Slopes.lean#L29) |
| Lemma 10 · Upper semicontinuity | [`Selection.Varies.update_ct`](lean/Selection/Channel.lean#L87), [`Selection.Varies.cost_ct`](lean/Selection/Channel.lean#L82), [`Selection.optimum_usc`](lean/Selection/Variational.lean#L65) |
| Lemma 11 · Uniform pinning and factorization (20) | [`Selection.pin_gain`](lean/Selection/PinGain.lean#L34), [`Selection.pin_budget`](lean/Selection/Smooth.lean#L65), [`Selection.WeakDep.cell`](lean/Selection/Factorization.lean#L78), [`Selection.WeakDep.factor`](lean/Selection/SampleError.lean#L32), [`Selection.WeakDep.mixed`](lean/Selection/MixedCell.lean#L47), [`Selection.WeakDep.time`](lean/Selection/TimeGain.lean#L60) |
| Lemma 11 · Variance, grid shift and finite net | [`Selection.Marked.conditional_variance`](lean/Selection/PoissonVariance.lean#L73), [`Selection.Marked.mixture_variance`](lean/Selection/ProductVariance.lean#L73), [`Sparse.Process.Realizes.truncated_limits`](lean/Selection/MarkMoments.lean#L100), [`Sparse.Process.variance_bound`](lean/Selection/MarkVariance.lean#L71), [`Selection.Mesh.probe_deviation`](lean/Selection/Clock.lean#L41), [`Selection.Mesh.uniform_deviation`](lean/Selection/Clock.lean#L79), [`Selection.Mesh.pooled_compare`](lean/Selection/Mesh.lean#L82). The variance bound (21) applies to the unclipped log likelihood. |
| Proposition 12 · Moving maximizer (24) | [`Selection.Mesh.no_contact`](lean/Selection/Uniform.lean#L55), [`Selection.Window.lower`](lean/Selection/Lower.lean#L40), [`Sparse.Side.touch_exists`](lean/SideLower.lean#L52), [`Sparse.Side.Touch.interior`](lean/SideLower.lean#L84), [`Sparse.Side.Touch.time_slope`](lean/SideLower.lean#L106), [`Sparse.Side.Touch.probe_slope`](lean/SideLower.lean#L118), [`Sparse.Side.lower`](lean/SideLower.lean#L148) |
| §7 · Insertion and repeated vertices | [`Selection.full_insertion`](lean/Selection/Paired.lean#L111), [`Selection.repeats_limit`](lean/Selection/Arity.lean#L64), [`Selection.paired_actual`](lean/Selection/Paired.lean#L82), [`Selection.paired_ideal`](lean/Selection/Paired.lean#L99) |
| Lemma 13 · Common reference and exponents | [`Selection.Regular.replica`](lean/Selection/Replica.lean#L48), [`Selection.WeakDep.pairError`](lean/Selection/PairError.lean#L89), [`Selection.paired_gram_bound`](lean/Selection/PairGram.lean#L68), [`Selection.paired_exp_bound`](lean/Selection/PairGram.lean#L84) |
| Lemma 14 · Unnormalized masses and cost | [`Selection.diff_second`](lean/Selection/Bridge.lean#L24), [`Selection.Window.bridge`](lean/Selection/Bridge.lean#L77), [`Selection.Bridge.cost_le`](lean/Selection/CompareCost.lean#L53) |
| Lemma 15 · Old and fresh posteriors | [`Selection.fresh_identity`](lean/Selection/ReadPair.lean#L65), [`Selection.old_identity`](lean/Selection/ReadPair.lean#L76), [`Sparse.Transport.plan_couples`](lean/Selection/InsertionCoupling.lean#L64), [`Sparse.Transport.old_new`](lean/Selection/InsertionCoupling.lean#L81), [`Selection.Bridge.wasserstein_bound`](lean/Selection/TransportBound.lean#L89), [`Selection.test_transport`](lean/Selection/Transport.lean#L81) |
| Lemma 16 · A single centered test | [`Selection.center_bound`](lean/Selection/Center.lean#L59), [`Selection.Centered.cancel`](lean/Selection/Exchange.lean#L113), [`Sparse.Side.central`](lean/SideCenter.lean#L17), [`Sparse.Side.major_near`](lean/SideCenter.lean#L34) |
| Proposition 17 · One grid and the upper bound | [`Selection.grid_increment`](lean/Selection/GridStep.lean#L41), [`Selection.Window.upper`](lean/Selection/Upper.lean#L46), [`Sparse.Side.sumGrid_eq`](lean/SideUpper.lean#L24), [`Sparse.Side.mean_transferX`](lean/SideUpper.lean#L79), [`Sparse.Side.grid_incrementX`](lean/SideUpper.lean#L111), [`Sparse.Side.increments`](lean/SideUpper.lean#L125), [`Sparse.Side.upper`](lean/SideUpper.lean#L153) |
| §8 · Vanishing rates and uniform approximation (35) | [`Selection.Valid.blur_cost`](lean/Selection/Soften.lean#L102), [`Selection.soft_uniform`](lean/Selection/Soften.lean#L26), [`Selection.nonnegative_limit`](lean/Selection/Nonnegative.lean#L84), [`Sparse.Side.near`](lean/SideLimit.lean#L36), [`Sparse.Side.finite_close`](lean/SideLimit.lean#L64), [`Sparse.Side.exposure`](lean/SideLimit.lean#L79) |
| §8.1 · Recovering known cases | [`Selection.bethe_direction`](lean/Selection/BetheDerivative.lean#L85), [`Selection.strict_second_fixed`](lean/Selection/BetheDerivative.lean#L113), [`Sparse.Side.unrestricted`](lean/Selection/Unrestricted.lean#L61), [`Sparse.Binary.disassortative_convex`](lean/Selection/BinarySymmetry.lean#L78) |
| Theorem 18(i) · Simultaneous probe comparison (§9.1) | [`Selection.Optimizers.superadditive`](lean/Optimizers/Synergy.lean#L48), [`Selection.Optimizers.finite_comparison`](lean/Optimizers/Frozen.lean#L48), [`Selection.Optimizers.everywhere`](lean/Optimizers/EveryProbe.lean#L36), [`Selection.Optimizers.Statement.all_probes`](lean/Optimizers/Statement.lean#L17) |
| Theorem 18(ii) · Full support, differentiability and uniqueness (§9.2) | [`Selection.Optimizers.probe_ext`](lean/Optimizers/Separation.lean#L52), [`Selection.Optimizers.full_support`](lean/Optimizers/Support.lean#L37), [`Selection.Optimizers.equal_on_support`](lean/Optimizers/Equality.lean#L34), [`Selection.Optimizers.Statement.regular`](lean/Optimizers/Statement.lean#L29), [`Selection.Optimizers.Statement.uniqueness`](lean/Optimizers/Statement.lean#L36) |
| §§9.2 and 10.1 · Two-slot Bernoulli specialization | [`Sparse.Edges.simple_profile`](lean/BernUnique.lean#L40), [`Sparse.Edges.simple_uniqueness`](lean/BernUnique.lean#L67), [`Selection.Dilute.fixed_trivial`](lean/Dilute/Unique.lean#L67), [`Selection.Dilute.broadcast_iff`](lean/Dilute/Tree.lean#L41), [`Sparse.SBM.binary_unique`](lean/Selection/BinaryUniqueness.lean#L23), [`Sparse.SBM.binary_regular`](lean/Selection/BinaryUniqueness.lean#L51). Binary uniqueness above the Kesten–Stigum bound uses the cited graph and tree inputs. The prediction for five or more communities is not a theorem. |
| §10.1 · Invariant trials with three or four communities | [`Sparse.Potts.invariant`](lean/Selection/Multicolor.lean#L56), [`Sparse.Potts.trial_bound`](lean/Selection/MulticolorBethe.lean#L126), [`Sparse.Potts.rescale_strict`](lean/Selection/MulticolorScale.lean#L76), [`Sparse.Potts.near_threshold`](lean/Selection/MulticolorScale.lean#L97), [`Sparse.Potts.invariant_gap`](lean/Selection/MulticolorGap.lean#L20). The graph input includes equality of the critical degree to the Kesten–Stigum bound in the regime of the remark. |
| Proposition 19 · Suboptimal extreme starts (§10.2 and Appendix B) | [`Selection.Extremes.strength_next`](lean/Extremes/Minimum.lean#L42), [`Selection.Extremes.spread_next`](lean/Extremes/Gate.lean#L53), [`Selection.Extremes.ignorance`](lean/Extremes/Examples.lean#L14), [`Selection.Extremes.informed`](lean/Extremes/Examples.lean#L54), [`Selection.Extremes.optimal`](lean/Extremes/Optimum.lean#L27), [`Selection.Extremes.Statement.neither`](lean/Extremes/Statement.lean#L17). The proof scales bounds in bits by log 2. |
| Appendix A · Posterior means and compensator | [`Sparse.Binary.invariant`](lean/BinaryMeans.lean#L24), [`Sparse.Binary.incoming`](lean/BinaryMeans.lean#L64), [`Sparse.Binary.fixed_iff`](lean/BinaryMeans.lean#L74), [`Sparse.Binary.exponent`](lean/BinaryShift.lean#L68) |
| Appendix A · Additive constant | [`Sparse.Binary.affine`](lean/BinaryShift.lean#L17), [`Sparse.Binary.site_shift`](lean/BinaryShift.lean#L50), [`Sparse.Binary.normalization`](lean/BinaryShift.lean#L56), [`Sparse.Binary.fromMean_inv`](lean/Selection/BinaryExperiment.lean#L31), [`Sparse.Binary.scalar_bary`](lean/Selection/BinaryExperiment.lean#L39) |
| Appendix A · Directional stationarity | [`Sparse.Binary.directional_derivative`](lean/Selection/BinaryStationarity.lean#L44), [`Sparse.Binary.stationary_iff`](lean/Selection/BinaryStationarity.lean#L61), [`Sparse.Binary.critical_iff`](lean/Selection/BinaryStationarity.lean#L81), [`Sparse.Binary.stationary_zero`](lean/Selection/BinaryStationarity.lean#L93) |
| Appendix A · Binary proposals and pointwise convergence | [`Sparse.Proposals.graph_intensity`](lean/Selection/ProposalLimit.lean#L23), [`Sparse.Proposals.log_partition`](lean/Selection/Proposals.lean#L126), [`Sparse.Proposals.finite_comparison`](lean/Selection/Proposals.lean#L153), [`Sparse.Proposals.finite_error`](lean/Selection/ProposalLimit.lean#L42), [`Sparse.Proposals.offset_limit`](lean/Selection/ProposalLimit.lean#L123), [`Sparse.Binary.enriched_limit`](lean/BinaryLimit.lean#L17). The viscosity comparison is a cited result. |

## Verification record

A root is a named proof exported with its dependencies. The index includes theorem and lemma declarations, proof-valued instances and projections. Lean 4.36.0, Lean4Lean and Nanoda checked the same standalone export of 1,034 roots. Lean4Lean checked 50,825 declarations including dependencies.

| Namespace | Roots |
| --- | ---: |
| Selection (core) | 236 |
| Selection.Dilute | 70 |
| Selection.Extremes | 137 |
| Selection.Optimizers | 141 |
| Sparse.Binary | 75 |
| Sparse.Counts | 9 |
| Sparse.Edges | 26 |
| Sparse.Edits | 21 |
| Sparse.Potts | 58 |
| Sparse.Process | 72 |
| Sparse.Proposals | 25 |
| Sparse.SBM | 118 |
| Sparse.Side | 39 |
| Sparse.Transport | 7 |
| **Combined release** | **1,034** |

[Release.lean](lean/Release.lean) imports the project. [Audit.lean](lean/Audit.lean) checks the axiom dependencies of each root. The [verification record](VERIFICATION.txt) records the exact toolchain, the root list, the SHA-256 digest of the export and all three replays. A second export from the same build reproduced the recorded digest. The export audit requires a proof term for each root and permits only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Run from the root of the unpacked release. The manifest covers every supplied file except itself. On Linux, `sha256sum -c SHA256SUMS` is equivalent.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
./build.sh --check
python3 -B checks/run.py
```

[build.sh](build.sh) compiles three times in a temporary directory, verifies the final diagnostics and checks the internal references and bibliography. With no arguments it writes the PDF. The reference build used TeX Live 2026, pdfTeX 1.40.29, LaTeX 2026-11-01, `amsart` 2.20.6 and Latin Modern. Matching the TeX distribution and fonts matters for byte identity. The bibliography is in the source. The archive link in the paper points to this version on Zenodo.

**Build and audit.** Install Elan and Git. The first run needs network access to fetch the pinned dependencies. The script runs Lake and Lean, then checks the root list and fails on any axiom outside the allowlist. Omit `--cache` when dependencies are already built.

```sh
./lean/verify.sh --cache
```

The [toolchain](lean/lean-toolchain) selects Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The [Lake manifest](lean/lake-manifest.json) pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies.

**Export and replay.** For this step, supply Python 3 and compatible builds of `leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin` in the pinned toolchain's `bin` directory. The checkers must support export format 3.1.0. The script creates one temporary proof export, validates its records, runs all three checkers on it and removes the export. For a first build and replay in one command use `./lean/verify.sh --cache --replay`.

```sh
./lean/verify.sh --replay
```

**Example calculations.** The [check script](checks/examples.py) uses Python 3.10 or later and standard-library rational arithmetic. It checks the ninth-order exponential bound, the entropy and affinity estimates for Proposition 19 (Appendix B) and the explicit witness bound for Theorem 4 (§10.1). Only the displayed decimals use floating point.

```sh
set -eu
out=$(mktemp -d)
python3 -B checks/examples.py > "$out/examples.txt"
cmp checks/examples.txt "$out/examples.txt"
```

**Additional checks.** [The check runner](checks/run.py) repeats the exact example comparison and runs the following diagnostics using Python 3.10 or later and the standard library.

- [Finite identities](checks/finite_identities.py) compares independent count and list sums for asymmetric binary tables with zero rates and nonuniform labels at n = 2, 3, 4. It includes the repeated-index correction and bounds the entropy omitted at the Poisson cutoff. It also checks the entropy conversion off the fixed-point set, mixed differences under martingale refinements, update monotonicity, the graph divergence and posterior-agreement bounds for small graphs and both signs of contrast, and the additive constant in Appendix A.
- [Component counts and thinning](checks/components.py) checks the branching-process formula and normalized divergence shift, then thins small graphs explicitly under both planted and null laws. These floating-point diagnostics are separate from the mathematical proofs.
- [Statement checks](checks/statements.py) compares the 16 printed statements and their section variables with the indexed Lean sources. It checks replay metadata and the local declaration links. A replay itself requires the tools above.

## Citation and rights

Amund S. Erichsen, *Fixed-point selection for the Bethe free energy in sparse inference*, preprint, version 1.0.0, December 2026.
[doi:10.5281/zenodo.25385661](https://doi.org/10.5281/zenodo.25385661) · [GitHub release](https://github.com/aserich/math/releases/tag/selection-v1.0.0)

Copyright © 2026 Amund S. Erichsen. All rights reserved in the manuscript and LaTeX sources.
The [MIT license](LICENSE-MIT.txt) applies only to the author's Lean source files,
Python scripts and shell scripts. Third-party dependencies retain their own licenses.
