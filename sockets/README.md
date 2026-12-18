# Bethe entropy on random lifts and factor graphs with prescribed degrees

Amund S. Erichsen · [amund.s.erichsen@proton.me](mailto:amund.s.erichsen@proton.me)

[Paper](sockets.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25394897) · [BibTeX](citation.bib) · [LaTeX](tex/sockets.tex) · [Verification appendix](tex/certificate.tex) · [Proof index](lean/INDEX.tsv) · [Verification log](VERIFICATION.txt) · [Checksums](SHA256SUMS)

**Theorems 1 and 2** give the fixed-point selection principle and the half-bit gap. The latter is computed directly for both a two-pool matching and a random lift. **Corollary 3** specializes the theorem to protograph and multi-edge-type LDPC codes.

**Scope.** Theorem 1 treats independent finite labels and independent pool matchings of repeated finite batches. Reports can have arbitrary measurable output spaces. Corollary 23 gives convergence in mean square over matchings, including after conditioning on simplicity. Theorem 24 concerns growing multigraphs with finitely many pools, countably many types, finite outputs by type, a uniform likelihood bound and weighted first-moment convergence.

With arbitrary binary-input channels the parity formula describes independent fair bits with a public syndrome, equivalently a codeword sent after adding a known uniform dither. Symmetric outputs allow the dither to be removed. Section 2.3 compares one pool with several and shows how an asymmetric channel distinguishes cosets. Section 2.4 checks the formula on a punctured protograph with parallel edges.

**Section 2.2** works out random lifts of the [rate-1/2 AR4JA protograph](https://lup.lub.lu.se/search/files/5619574/3731625.pdf#page=7) on the binary erasure channel. The reported BP threshold is about 0.4387. The [Lean proof](lean/Incidence/MAPBracket.lean) and [independent interval check](checks/ar4ja.py) certify **0.4997307252 < ε_MAP < 0.4997307253** for the onset of positive limiting conditional entropy. The 15 base edges have separate erasure messages, including parallel edges. The second variable is punctured.

**Verification scope.** The unified [Lean project](lean/) contains 1,552 audited theorem roots. Theorem 2 is checked both by counting components and in the coordinates of Corollary 3. The protograph proof covers measurable local outputs, the syndrome and dither reductions, and the AR4JA entropy threshold. The [traceability table](#traceability) also gives the simple-graph and random-profile results. Appendix A distinguishes direct results, combinations, alternative proofs, explicit hypotheses and written steps. The formal measurable-output statements integrate posterior entropy using the likelihood-vector law. Sufficiency for the original reports and the explicit mean-square conclusion are explained in the paper. All four general measurable wrappers apply at positive variable count as required here.

The [Selection paper](https://doi.org/10.5281/zenodo.25385661) develops the ordered comparison and centered test for sparse count observations. The [LDPC paper](https://doi.org/10.5281/zenodo.25387521) proves the one-pool symmetric-channel formula directly and includes a second proof using the shared socket construction. This distribution builds independently of both.

[Selection and the half-bit gap (p. 2)](sockets.pdf#page=2) · [Proof strategy (p. 4)](sockets.pdf#page=4) · [Protograph formula and AR4JA (pp. 5–7)](sockets.pdf#page=5) · [One pool versus several (p. 7)](sockets.pdf#page=7) · [Sampling (p. 13)](sockets.pdf#page=13) · [Lower bound (p. 18)](sockets.pdf#page=18) · [Centered test (p. 19)](sockets.pdf#page=19) · [Insertion (p. 21)](sockets.pdf#page=21) · [Measurable outputs (p. 26)](sockets.pdf#page=26) · [Countable profiles (pp. 28–32)](sockets.pdf#page=28) · [Formal verification (p. 33)](sockets.pdf#page=33)

[Statement guide](#statement-guide) · [Traceability](#traceability) · [Verification record](#verification-record) · [Reproduction](#reproduction)

## Statement guide

| Manuscript | Lean |
| --- | --- |
| Batch with `d` variables, `m` factors and `k` sockets on each side | `v` and `w` give the owners. `tag` is the socket pool. The matching `e` sends each factor socket to a variable socket of the same pool. |
| Finite observations | The type [`Obs`](lean/Sockets/Statement.lean#L12) integrates functions of a likelihood vector against the reference law. [`channel`](lean/Sockets/Statement.lean#L18) constructs it from a finite likelihood table. The nonnegativity and normalization hypotheses turn each reference mass times its likelihood into the observation probability. `own` makes a factor depend only on its assigned inputs. |
| Conditional entropy of the graph | [`test`](lean/Sockets/Statement.lean#L31) weights a function of the normalized posterior by the predictive mass. A zero mass contributes zero. `posterior` averages `test r shannon` over the matching and all observations, then divides by `n` and `d`. The unit is nats per variable. |
| Site and factor terms | [`messages` and `stationary`](lean/Sockets/Typed.lean#L23) implement the routed update with a single socket omitted. Equality is tested against every continuous function. `uncertainty` keeps all sockets at the site and subtracts the expected total correlation at each factor. Unused positions in a factor remain independent. `t = 1` is the observed ensemble. |
| Random lifts and parity | [`lifted`](lean/Sockets/RandomLift.lean#L15) averages over an independent permutation per incidence. Use `tag = id` in [`parity_selection`](lean/Incidence/Protograph.lean#L25) for a lift, or give all sockets of one edge type a common tag. Each check has likelihood twice the indicator of its parity relative to a fair output. Divide the resulting nats by `Real.log 2` for bits. |
| Countable types | [`Population`](lean/Profiles/Population.lean#L20) records measures of variable and factor types, balanced by pool. In the profile theorem `T` is the finite set of pools and `s n` can be the variable count. |

<details>
<summary>Five of the fourteen theorem signatures in Appendix A.2, with the main definitions</summary>

The excerpts use local parameters from the linked sources. Theorem proofs are omitted. Use the complete modules for replay.

**[Sockets.Statement · Probability vectors, observations and posterior weighting](lean/Sockets/Statement.lean)**

```lean
abbrev Prob (X : Type) [Fintype X] := ↥(stdSimplex ℝ X)
abbrev Law (X : Type) [Fintype X] := ProbabilityMeasure (Prob X)
abbrev Obs (X : Type) := ((X → ℝ) → ℝ) → ℝ
def product {X : Type} : {d : ℕ} → (Fin d → (X → ℝ) → ℝ) → ((Fin d → X) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | _+1, D, f => D 0 fun x => product (Fin.tail D) fun w => f (Fin.cons x w)

variable {S Q Y A R : Type} [Fintype S] [Fintype Q] [DecidableEq Y] [Fintype A] [Fintype R] {k : ℕ}
def channel (r : Prob A) (L : A → S → ℝ) : Obs S := fun f => ∑ y, r y * f (L y)
def allOf (D : Fin k → Obs S) : Obs S := fun f => product D fun w => f fun x => ∏ i, w i x

def mean (μ : Law Q) (f : Prob Q → ℝ) := ∫ q, f q ∂(μ : Measure (Prob Q))

def test (p : Prob S) (f : Prob S → ℝ) (v : S → ℝ) : ℝ := by
  classical
  let u := fun x => max (p x * v x) 0
  let r : Prob S := if h : 0 < ∑ x, u x ∧ ∀ x, 0 ≤ u x then
    ⟨fun x => u x / ∑ i, u i, fun x => div_nonneg (h.2 x) h.1.le,
     by rw [← Finset.sum_div]; exact div_self h.1.ne'⟩ else p
  exact (∑ x, u x) * f r

variable (p : Prob S) (v : Fin k → S → Q) (tag : Fin k → Y) (L : Obs S) (W : Obs (Fin k → Q))
def route (i : Fin k) (f : Fin k → ℝ) :=
  let T := Finset.univ.filter fun j => tag j = tag i
  ∑ j, (if j ∈ T then (T.card:ℝ)⁻¹ else 0) * f j
def independent (q : Fin k → Prob Q) (z : Fin k → Q) := ∏ j, q j (z j)

def site (D : Fin k → Obs S) : Obs S := fun f => L fun u => allOf D fun w => f (u*w)
```

**[Sockets.Statement.Typed · Messages and stationarity](lean/Sockets/Typed.lean)**

```lean
variable {Q Y A R : Type} [Fintype Q] [DecidableEq Y] [Fintype A] [Fintype R] {k d m : ℕ}
variable (p : Fin d → Prob Q) (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y)
  (L : Fin d → Obs Q) (W : Fin m → Obs (Fin k → Q)) (t : ℝ) (μ : Fin k → Law Q)

def rows (p : Fin d → Prob Q) : Prob (Fin d → Q) :=
  ⟨independent p,fun z => Finset.prod_nonneg fun i _ => (p i).2.1 (z i),by
    unfold independent; rw [← Fintype.prod_sum]; simp⟩

def messages (a : Fin d) (j : Fin k) : Obs Q :=
  if a = v j then fun f => Statement.route tag j fun i =>
    (1-t) * f 1 + t * product (fun l => mean (μ l)) fun q => W (w i) fun u =>
      f fun x => ∑ z, independent (Function.update q i (atom x)) z * u z
  else fun f => f 1

def stationary := ∀ i f, Continuous f → mean (μ i) f = Statement.route tag i fun j =>
  let a := v j
  site (L a) (Function.update (messages v w tag W t μ a) j (fun h => h 1)) (test (p a) f)
```

**[Sockets.Statement.Typed.conditional_selection](lean/Sockets/EntropyStatement.lean)**

```lean
variable {Q Y A R X : Type} [Fintype Q] [Fintype X] [DecidableEq Y] [Fintype A] [Fintype R]
  {k d m : ℕ} (p : Fin d → Prob Q) (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y)
  (L : Fin d → Obs Q) (W : Fin m → Obs (Fin k → Q)) (t : ℝ) (μ : Fin k → Law Q)

def shannon (q : Prob X) := -∑ i, q i * log (q i)
def correlation (q : Prob (Fin k → Q)) :=
  (∑ i, shannon (project (fun z => z i) q)) - shannon q

def uncertainty :=
  ((∑ a, site (L a) (messages v w tag W t μ a) (test (p a) shannon)) -
    t * ∑ r, W r fun u => product (fun i => mean (μ i)) fun q =>
      test (rows q) correlation u) / d

/-- Average over the observed wiring and over all observations with
    their true joint probability. Each batch contains d variables. -/
def posterior (n : ℕ) : ℝ := by
  classical
  let G := {e : Equiv.Perm (Fin n × Fin k) // ∀ x, tag (e x).2 = tag x.2}
  letI : Fintype G := Fintype.ofFinite G
  let D := allOf fun i f => L i fun u => f fun z : Fin d → Q => u (z i)
  let r := rows fun _ : Fin n => rows p
  exact (∑ e : G, (Fintype.card G:ℝ)⁻¹ *
    (allOf (fun i => fun h => D fun u => h fun z => u (z i)) fun a =>
      allOf (fun i => fun h => allOf W fun u => h fun z => u fun j =>
        let y := e.val (i,j); z y.1 (v y.2)) fun b => test r shannon (a*b))) / n / d

theorem conditional_selection [Nonempty Q] [NeZero d] (α : Fin d → Prob A) (ρ : Fin m → Prob R)
    (U : Fin d → A → Q → ℝ) (K : Fin m → R → (Fin k → Q) → ℝ)
    (hU : ∀ i a x, 0 ≤ U i a x) (hu : ∀ i x, ∑ a, α i a * U i a x = 1)
    (hK : ∀ r y z, 0 ≤ K r y z) (hk : ∀ r z, ∑ y, ρ r y * K r y z = 1)
    (own : ∀ r y x z, (∀ j, w j = r → x j = z j) → K r y x = K r y z) :
    let L := fun i => channel (α i) (U i)
    let W := fun r => channel (ρ r) (K r)
    ∃ C : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ μ, stationary p v w tag L W t μ ∧
      uncertainty p v w tag L W t μ = C t ∧
      ∀ ν, stationary p v w tag L W t ν → uncertainty p v w tag L W t ν ≤ C t) ∧
      Tendsto C (𝓝[<] 1) (𝓝 (C 1)) ∧ Tendsto (posterior p v tag L W) atTop (𝓝 (C 1))
```

**[Sockets.Statement.Typed.random_lift](lean/Sockets/RandomLift.lean)**

```lean
variable {Q A R : Type} [Fintype Q] [Fintype A] [Fintype R] [Nonempty A] [Nonempty R]
  {k d m : ℕ} (p : Fin d → Prob Q) (v : Fin k → Fin d) (w : Fin k → Fin m)
  (L : Fin d → Obs Q) (W : Fin m → Obs (Fin k → Q))

/-- The expected conditional entropy on a random lift. The independent
    permutations rewire the k base edges between the n copies. -/
def lifted (n : ℕ) : ℝ := by
  classical
  let D := allOf fun i f => L i fun u => f fun z : Fin d → Q => u (z i)
  let r := rows fun _ : Fin n => rows p
  let h := (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹
  exact (∑ σ : Fin k → Equiv.Perm (Fin n), (∏ _ : Fin k, h) *
    (allOf (fun i => fun f => D fun u => f fun z => u (z i)) fun a =>
      allOf (fun i => fun f => allOf W fun u => f fun z =>
        u fun j => z (σ j i) (v j)) fun b => test r shannon (a*b))) / n / d

theorem random_lift [Nonempty Q] [NeZero d] (U : Fin d → Q → Prob A) (K : Fin m → (Fin k → Q) → Prob R)
    (own : ∀ i x z, (∀ j, w j = i → x j = z j) → K i x = K i z) :
    let L := fun i => experiment (U i)
    let W := fun r => experiment (K r)
    ∃ μ, stationary p v w id L W 1 μ ∧
      (∀ ν, stationary p v w id L W 1 ν →
        uncertainty p v w id L W 1 ν ≤ uncertainty p v w id L W 1 μ) ∧
      Tendsto (lifted p v L W) atTop (𝓝 (uncertainty p v w id L W 1 μ))
```

**[Sockets.Protograph.parity_selection](lean/Incidence/Protograph.lean)**

```lean
variable {k d m : ℕ} {Y A : Type} [DecidableEq Y] [Fintype A]

def fairBit : Prob Bool :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩

/-- Each incidence contributes separately, including parallel incidences. -/
def parity (w : Fin k → Fin m) (r : Fin m) (x : Fin k → Bool) : Bool :=
  decide (((∑ i, if w i = r ∧ x i = true then 1 else 0 : ℕ) % 2) = 1)

/-- The reference measure on syndromes is fair. -/
def checkRatio (w : Fin k → Fin m) (r : Fin m) (y : Bool) (x : Fin k → Bool) : ℝ :=
  if y = parity w r x then 2 else 0

theorem parity_selection [NeZero d] (v : Fin k → Fin d) (w : Fin k → Fin m)
    (tag : Fin k → Y) (α : Fin d → Prob A) (U : Fin d → A → Bool → ℝ)
    (hU : ∀ i a x, 0 ≤ U i a x) (hu : ∀ i x, ∑ a, α i a * U i a x = 1) :
    let p := fun _ : Fin d => fairBit
    let L := fun i => channel (α i) (U i)
    let W := fun r => channel fairBit (checkRatio w r)
    ∃ μ, stationary p v w tag L W 1 μ ∧
      (∀ ν, stationary p v w tag L W 1 ν →
        uncertainty p v w tag L W 1 ν ≤ uncertainty p v w tag L W 1 μ) ∧
      Tendsto (posterior p v tag L W) atTop (𝓝 (uncertainty p v w tag L W 1 μ))
```

**[Codes.Density.Xor · Both matching models](lean/Incidence/HalfBit.lean)**

The definitions from Ends through pooled are in [Triples.lean](lean/Incidence/Triples.lean).

`lift = false` uses two pools and `lift = true` uses a separate pool for each incidence. The switch `tie` imposes equality of laws within a pool when set to true.

```lean
abbrev Ends := Fin 3 → Belief
def place (lift : Bool) (i : Fin 3) : Selection.Dist (Fin 3) :=
  if lift then Selection.atom i else Selection.Dist.uniform _
def feed (lift : Bool) (x : Ends) (i : Fin 3) : Rate Bool :=
  pick (place lift i) (fun j => send 1 (x j))
def site (lift : Bool) (x : Ends) := remaining fair (stack (feed lift x))
def cavity (lift : Bool) (x : Ends) (i : Fin 3) :=
  out fair (stack (omitAt (feed lift x) i))
def step (lift : Bool) (x : Ends) (i : Fin 3) :=
  lawSum fair (place lift i) (cavity lift x)

def bethe (lift : Bool) (a b : Ends) :=
  (site lift b + site lift a - ∑ i, pairCost (a i) (b i))/(2*log 2)
def closed (lift : Bool) (a b : Ends) :=
  a = step lift b ∧ b = step lift a
def pooled (lift : Bool) (x : Ends) :=
  lift = false → ∀ i, x i = x 0

def admissible (lift tie : Bool) (x : Ends) :=
  (∀ i, Bary fair (x i)) ∧ (tie = true → pooled lift x)
```

```lean
open Codes.Pools in
def graphBits (lift : Bool) (n : ℕ) :=
  if lift then (Selection.Dist.uniform (Lift n × Lift n)).E
    (fun p => conditionalBits (lifted (p.2 * p.1⁻¹))) / (2*n)
  else (Selection.Dist.uniform (Wiring n × Wiring n)).E
    (fun p => conditionalBits (p.2 * p.1⁻¹)) / (2*n)

theorem half_bit (lift : Bool) :
    Tendsto (graphBits lift) atTop (𝓝 0) ∧
    IsGreatest {z | ∃ a b, closed lift a b ∧ bethe lift a b = z} 0 ∧
    ∀ tie, IsGreatest {z | ∃ a b, admissible lift tie a ∧ admissible lift tie b ∧
      bethe lift a b = z} (1/2)
```

**[Profiles.Population · Update and objective](lean/Profiles/Population.lean)**

```lean
def taken (x : T → Trial Q) (a : Owner T Q b) := P.feed x ∘ a.tag
def whole (x : T → Trial Q) (a : Owner T Q b) := single a.prior a.obs.rate (P.taken x a)
def openPort (x : T → Trial Q) (a : Owner T Q b) := hole a.prior a.obs.rate (P.taken x a)
variable [Nonempty Q]
def update (x : T → Trial Q) (l : T) :=
  blend (P.left.pick l) (fun i => P.openPort x i.1 i.2)

def score (x : T → Trial Q) :=
  P.left.eval (P.whole x) - P.right.eval (fun r => r.deduction x)
```

**[Profiles.Statement.profiles](lean/Profiles/Statement.lean)**

```lean
variable {T Q : Type} [Fintype Q] [Nonempty Q] [Fintype T] [DecidableEq T] {b : ℝ}

theorem profiles (G : ℕ → Experiment T Q b) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hlarge : Tendsto s atTop atTop) (P : Population T Q b)
    (ha : ∀ i, Tendsto (fun n => (count (G n).a i:ℝ) / s n) atTop (𝓝 (P.left.wt i)))
    (hr : ∀ i, Tendsto (fun n => (count (G n).r i:ℝ) / s n) atTop (𝓝 (P.right.wt i)))
    (hx : Tendsto (fun n => Fintype.card (G n).X / s n) atTop (𝓝 P.left.amount))
    (hy : Tendsto (fun n => Fintype.card (G n).Y / s n) atTop (𝓝 P.right.amount))
    (hk : Tendsto (fun n => Fintype.card (G n).S / s n) atTop (𝓝 P.left.slots)) :
    ∃ x : T → Trial Q, P.update x = x ∧
      (∀ y, P.update y = y → P.score y ≤ P.score x) ∧
      Tendsto (fun n => (G n).cost .divergence / s n) atTop (𝓝 (P.score x)) ∧
      Tendsto (fun n => (G n).cost .information / s n) atTop (𝓝 (P.conditional - P.score x))
```

</details>

<details>
<summary>Applications, measurable observations and observed counts</summary>

These signatures use the local parameters of the linked modules. Entropies for binary applications are in bits. The AR4JA function `F` uses bits per base copy, with four transmitted bits per copy.

**[`Codes.Density.Xor.six_ports`](lean/Incidence/Gap.lean#L31)**

```lean
theorem six_ports (lift : Bool) :
    let V := MET.potential node check (tags lift) emptyL
    let B := DE node check (tags lift) emptyL
    let P := graph node check (tags lift) emptyL
    Tendsto (fun n => P.posteriorEntropy n / log 2) atTop (𝓝 0) ∧
    IsGreatest {z | ∃ x, B x = x ∧ V x = z} 0 ∧
    ∀ tie, IsGreatest {z | ∃ x, within lift tie x ∧ V x = z} (1/2)
```

**[`Codes.MET.protograph`](lean/Incidence/MultiEdge.lean#L55)**

```lean
theorem protograph :
    let U := channels K
    ∃ z, optimizer v w tag U z ∧
      Tendsto (fun n => (graph v w tag U).posteriorEntropy n / log 2) atTop (𝓝 z) ∧
      Tendsto (fun n => dithered v w tag U n / log 2) atTop (𝓝 z) ∧
      ((∀ i, Channel.Sym (K i)) →
       Tendsto (fun n => codeEntropy v w tag U n / log 2) atTop (𝓝 z))
```

**[`Codes.BEC.AR4JA.bracket`](lean/Incidence/MAPBracket.lean#L15)**

```lean
theorem bracket : 0.4997307252 < MAP ∧ MAP < 0.4997307253
```

**[`Codes.BEC.AR4JA.limits`](lean/Incidence/MAPBracket.lean#L26)**

```lean
theorem limits :
    F 0.4997307252 = 0 ∧ 0.00000000019 ≤ F 0.4997307253
```

**[`Codes.MET.one_pool`](lean/Incidence/MultiEdge.lean#L67)**

```lean
theorem one_pool [NeZero k] [NeZero d] {A : Type} [MeasurableSpace A]
    (W : Fin d → Bool → Measure A) [∀ i x, IsProbabilityMeasure (W i x)]
    (hs : ∀ i, Channel.Sym (W i)) :
    let t := fun _ : Fin k => ()
    let U := Coding.exactChannel W
    let P := Coding.design v w U
    ∃ x, SymmetricLaw x ∧ DE v w t U (common k x) = common k x ∧
      optimizer v w t U (functional P x / log 2) ∧
      IsGreatest (Set.range (fun y => functional P y / log 2)) (functional P x / log 2)
```

**[`Codes.Compare.all_channels`](lean/Incidence/Measurable.lean#L78)**

```lean
theorem all_channels :
    let P := profileLaw p v w tag L W
    ∃ c, IsGreatest {z | ∃ μ, P.step 1 μ = μ ∧ P.uncertainty 1 μ = z} c ∧
        Tendsto P.posteriorEntropy atTop (𝓝 c)
```

**[`Codes.Compare.simple_channels`](lean/Incidence/SimpleChannels.lean#L18)**

```lean
theorem simple_channels :
    let P := profileLaw p v w tag L W
    ∃ c, IsGreatest {z | ∃ μ, P.step 1 μ = μ ∧ P.uncertainty 1 μ = z} c ∧
        Tendsto P.posteriorEntropy atTop (𝓝 c) ∧
        Tendsto (fun n => Simple.average (Simple.simple P.tag P.home P.check n)
          (Simple.onWire P.model) / n / d) atTop (𝓝 c)
```

**[`Codes.MET.simple_protograph`](lean/Incidence/SimpleCodes.lean#L16)**

```lean
theorem simple_protograph :
    let U := channels K
    let P := graph v w tag U
    ∃ z, optimizer v w tag U z ∧
      Tendsto (fun n => Simple.average (simple tag v w n)
        (onWire P.model) / n / d / log 2) atTop (𝓝 z) ∧
      Tendsto (fun n => Simple.average (simple tag v w n)
        (fun e => (iid P.model.prior n).E (transmitted v w tag U e)) /
          n / d / log 2) atTop (𝓝 z) ∧
      ((∀ i, Channel.Sym (K i)) →
       Tendsto (fun n => Simple.average (simple tag v w n)
         (givenCode v w tag U) / n / d / log 2) atTop (𝓝 z))
```

**[`Profiles.Observed.from_counts`](lean/Incidence/ObservedEntropy.lean#L67)**

```lean
theorem from_counts {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    [∀ n, DiscreteMeasurableSpace (A n)]
    (R : ∀ n, Ω n → A n) (hr : ∀ n, Measurable (R n))
    (E : ∀ n, A n → Experiment T Q b)
    (h : Counts μ (fun n ω => E n (R n ω)) P) :
    let G := fun n ω => E n (R n ω)
    ∃ x : T → Trial Q, P.update x = x ∧
      (∀ y, P.update y = y → P.score y ≤ P.score x) ∧
      ToConst μ (normalized G .divergence) (P.score x) ∧
      ToConst μ (normalized G .information) (P.conditional - P.score x) ∧
      ToConst μ (entropyRate G) (P.priorEntropy - (P.conditional - P.score x)) ∧
      Tendsto (fun n => ∫ ω, normalized G .information n ω ∂μ n) atTop
        (𝓝 (P.conditional - P.score x)) ∧
      Tendsto (fun n => ∫ ω, entropyRate G n ω ∂μ n) atTop
        (𝓝 (P.priorEntropy - (P.conditional - P.score x))) ∧
      (UI μ (reports G) → Tendsto (fun n => ∫ ω, normalized G .divergence n ω ∂μ n)
        atTop (𝓝 (P.score x)))
```

</details>

## Traceability

Each link gives the statement, hypotheses and proof. [INDEX.tsv](lean/INDEX.tsv) records the source interval of each root. In the general library, `test` denotes either posterior averaging in the statement layer or an auxiliary experiment in the proof.

The random-profile theorem uses the distribution of the observed counts at each size. The count states form a discrete space. The underlying probability spaces can be arbitrary and can vary with size. The variable count tends to infinity in probability, and normalized counts and first moments converge in probability. For convergence of **expected divergence** it suffices in addition that the normalized number of reports be uniformly integrable.

| Result or step | Lean declarations and scope |
| --- | --- |
| Theorem 1 · Random lifts | [`Sockets.Statement.Typed.random_lift`](lean/Sockets/RandomLift.lean#L36), [`Sockets.Statement.Typed.lifted_eq`](lean/Sockets/RandomLift.lean#L25) |
| Theorem 1 · General matching and conditional entropy | [`Sockets.Statement.Typed.conditional_selection`](lean/Sockets/EntropyStatement.lean#L37), [`Sockets.Statement.Typed.kernels`](lean/Sockets/Kernels.lean#L28) |
| Theorem 2 · Component proof | [`Codes.Pools.components_exact`](lean/Incidence/Components.lean#L86), [`Codes.Pools.single_probability`](lean/Incidence/ClosedSets.lean#L55), [`Codes.Pools.lift_probability`](lean/Incidence/ClosedSets.lean#L83), [`Codes.Pools.triple`](lean/Incidence/Blocks.lean#L21), [`Codes.Pools.middle_cost`](lean/Incidence/Blocks.lean#L37), [`Codes.Pools.expected_components`](lean/Incidence/ComponentLimit.lean#L80), [`Codes.Pools.contracted`](lean/Incidence/ComponentLimit.lean#L90), [`Codes.Pools.two_pools`](lean/Incidence/ComponentLimit.lean#L122), [`Codes.Pools.six_lift`](lean/Incidence/ComponentLimit.lean#L128). A component contributes one bit. This proof applies independently to the two-pool matching and the three independent permutations in the contracted lift. |
| Theorem 2 · Half-bit gap | [`Codes.Density.Xor.consistent`](lean/Incidence/Triples.lean#L126), [`Codes.Density.Xor.ceiling`](lean/Incidence/Triples.lean#L79), [`Codes.Density.Xor.erase_formula`](lean/Incidence/HalfBit.lean#L28), [`Codes.Density.Xor.fixed_optimum`](lean/Incidence/HalfBit.lean#L40), [`Codes.Density.Xor.unrestricted`](lean/Incidence/HalfBit.lean#L49), [`Codes.Density.Xor.half_bit`](lean/Incidence/HalfBit.lean#L68). The fixed-point maximum is zero. Optimizing over all laws gives an extra half bit. |
| Theorem 2 · Six incidences in protograph coordinates | [`Codes.Density.Xor.draw`](lean/Incidence/SixRoutes.lean#L13), [`Codes.Density.Xor.de`](lean/Incidence/SixObjective.lean#L13), [`Codes.Density.Xor.identity`](lean/Incidence/SixObjective.lean#L54), [`Codes.Density.Xor.fixed`](lean/Incidence/SixObjective.lean#L34), [`Codes.Density.Xor.six_ports`](lean/Incidence/Gap.lean#L31). Both pooling arrangements and the optional equality within pools use the same site and check expressions as Corollary 3. |
| Corollary 3 · Protographs and multi-edge-type channels | [`Sockets.Protograph.parity_selection`](lean/Incidence/Protograph.lean#L25) gives the finite-table specialization. [`Codes.MET.check_identity`](lean/Incidence/Bias.lean#L33), [`Codes.MET.update`](lean/Incidence/Bias.lean#L88), [`Codes.MET.objective`](lean/Incidence/Bias.lean#L93), [`Codes.MET.formula`](lean/Incidence/MultiEdge.lean#L24), [`Codes.MET.protograph`](lean/Incidence/MultiEdge.lean#L55) give the degree-dependent update in bias coordinates, the entropy functional and the limit with a different measurable output space allowed at each site. |
| Corollary 3 · Dither and symmetry | [`Codes.MET.dither_section`](lean/Incidence/Dither.lean#L29), [`Codes.MET.dither`](lean/Incidence/Dither.lean#L86), [`Codes.MET.dither_identity`](lean/Incidence/CodedBits.lean#L80), [`Codes.MET.zero_syndrome`](lean/Incidence/CodedBits.lean#L93), [`Codes.MET.symmetric_full`](lean/Incidence/ChannelFlip.lean#L12). Public dither and the syndrome formula agree for general channels. The zero-syndrome reduction uses output symmetry. |
| §2.2 · Restricted fixed set | [`Sockets.witness_on`](lean/Incidence/Constrained.lean#L13), [`Sockets.close_on`](lean/Incidence/Constrained.lean#L52), [`Sockets.Ready.ideal_on`](lean/Incidence/Restricted.lean#L30), [`Sockets.Ready.growth_on`](lean/Incidence/Restricted.lean#L50), [`Sockets.Ready.upper_on`](lean/Incidence/Restricted.lean#L113), [`Sockets.Ready.maximum_on`](lean/Incidence/Restricted.lean#L154). [`Codes.Affine.pinned`](lean/Incidence/Affine.lean#L107), [`Codes.Affine.scalar_or_fair`](lean/Incidence/Corners.lean#L14), [`Codes.Affine.flat_posterior`](lean/Incidence/Corners.lean#L50), [`Codes.Affine.supported`](lean/Incidence/Corners.lean#L74), [`Codes.Affine.restricted`](lean/Incidence/Corners.lean#L101) identify the three allowed biases. |
| §2.2 · Erasure reduction | [`Codes.BEC.de_bec`](lean/Incidence/ErasureSites.lean#L114), [`Codes.BEC.checkLoss_eq`](lean/Incidence/ErasureEdge.lean#L78), [`Codes.BEC.supported_maximum`](lean/Incidence/ErasureFormula.lean#L12), [`Codes.BEC.scalar_fixed`](lean/Incidence/ErasureFormula.lean#L61), [`Codes.BEC.energy`](lean/Incidence/ErasureFormula.lean#L80), [`Codes.BEC.erasure_formula`](lean/Incidence/ErasureFormula.lean#L89), [`Codes.BEC.trapped`](lean/Incidence/ErasureBounds.lean#L61). All 15 edge coordinates are retained in the AR4JA instance. |
| §2.2 · AR4JA lower endpoint | [`Codes.BEC.AR4JA.matrix`](lean/Incidence/BaseMatrix.lean#L28), [`Codes.BEC.AR4JA.formula`](lean/Incidence/BaseMatrix.lean#L52), [`Codes.BEC.AR4JA.decode`](lean/Incidence/SmallBox.lean#L67), [`Codes.BEC.AR4JA.coalesce`](lean/Incidence/Orbits.lean#L52), [`Codes.BEC.AR4JA.certify`](lean/Incidence/IntervalTree.lean#L102), [`Codes.BEC.AR4JA.partition_valid`](lean/Incidence/Partition.lean#L145), [`Codes.BEC.AR4JA.excluded`](lean/Incidence/Partition.lean#L148). The kernel verifies the covering partition at ε = 0.499730725201. |
| §2.2 · AR4JA upper endpoint and strict bracket | [`Codes.BEC.AR4JA.interval_valid`](lean/Incidence/InvariantBox.lean#L43), [`Codes.BEC.AR4JA.positive_value`](lean/Incidence/InvariantBox.lean#L46), [`Codes.BEC.AR4JA.per_bit`](lean/Incidence/EntropyScale.lean#L71), [`Codes.BEC.AR4JA.ordered`](lean/Incidence/EntropyScale.lean#L92), [`Codes.BEC.AR4JA.limits`](lean/Incidence/MAPBracket.lean#L26), [`Codes.BEC.AR4JA.bracket`](lean/Incidence/MAPBracket.lean#L15). The invariant box at ε = 0.499730725299 has positive value after 120 updates. Monotonicity transfers the bounds to the reported endpoints. Neither Python nor a numerical oracle is used by the Lean proof. |
| §2.3 · One pool | [`Codes.MET.one_pool`](lean/Incidence/MultiEdge.lean#L67) identifies the fixed-point maximum with the unrestricted maximum of [`Codes.Coding.bms`](lean/GeneralBMS.lean#L38) for symmetric channels. |
| §2.3 · Asymmetric cosets | [`Codes.Cosets.even`](lean/Incidence/PairChannel.lean#L16), [`Codes.Cosets.odd`](lean/Incidence/PairChannel.lean#L21), [`Codes.Cosets.differs`](lean/Incidence/PairChannel.lean#L27), [`Codes.Cosets.independent`](lean/Incidence/PairChannel.lean#L41), [`Codes.Cosets.disjoint`](lean/Incidence/PairChannel.lean#L77), [`Codes.Cosets.pair_gap`](lean/Incidence/PairChannel.lean#L86). The two conditional entropies differ even in disjoint lifts. |
| §2.4 · Parallel incidences | [`Codes.Parallel.noisy`](lean/Incidence/Parallel.lean#L12), [`Codes.Parallel.laws`](lean/Incidence/Parallel.lean#L53), [`Codes.Parallel.erased`](lean/Incidence/Parallel.lean#L60), [`Codes.Parallel.penalty_one`](lean/Incidence/ParallelValue.lean#L39), [`Codes.Parallel.parallel`](lean/Incidence/ParallelValue.lean#L70), [`Codes.Parallel.limit`](lean/Incidence/ParallelLimit.lean#L13). The independent permutation argument uses [`Codes.Parallel.dimension`](lean/Incidence/Cycles.lean#L41), [`Codes.Parallel.harmonic`](lean/Incidence/Harmonic.lean#L32), [`Codes.Parallel.sublinear`](lean/Incidence/Harmonic.lean#L45), [`Codes.Parallel.difference_entropy`](lean/Incidence/Fibre.lean#L53), [`Codes.Parallel.syndrome_entropy`](lean/Incidence/Fibre.lean#L85), [`Codes.Parallel.bounded`](lean/Incidence/CycleLimit.lean#L22), [`Codes.Parallel.direct`](lean/Incidence/CycleLimit.lean#L45). |
| Corollary 4 · Divergence and mutual information | [`Sockets.Statement.Typed.sockets`](lean/Sockets/Typed.lean#L41), [`Sockets.Statement.Typed.information_limit`](lean/Sockets/Information.lean#L32), [`Sockets.saturation`](lean/Sockets/Support.lean#L99) |
| Proposition 5 · Grouped batch | [`Sockets.Statement.sockets`](lean/Sockets/Statement.lean#L65), [`Sockets.Ready.limit`](lean/Sockets/Limit.lean#L13), [`Sockets.Ready.attained`](lean/Sockets/Limit.lean#L22) |
| Lemma 6 · Information order | [`Selection.Finer.diff_convex`](lean/Selection/Gap.lean#L104), [`Sockets.message_mono`](lean/Sockets/Incoming.lean#L87), [`Sockets.Sound.B_mono`](lean/Sockets/Model.lean#L109). The first link is an imported result in the proof dependencies. |
| Lemma 7 · Tangent estimates | [`Sockets.H_tangent`](lean/Sockets/Edge.lean#L35), [`Sockets.Sound.F_tangent`](lean/Sockets/Model.lean#L113) |
| Lemma 8 · Ascent and attainment | [`Sockets.Sound.step`](lean/Sockets/Ascent.lean#L49), [`Sockets.Sound.ascend`](lean/Sockets/Ascent.lean#L52), [`Sockets.Sound.maximum`](lean/Sockets/Ascent.lean#L56) |
| Lemma 9 · Supporting values | [`Sockets.fixed_support`](lean/Sockets/Support.lean#L32), [`Sockets.saturation`](lean/Sockets/Support.lean#L99) |
| Lemma 10 · Sampling and disclosures | [`Sockets.placement`](lean/Sockets/Placement.lean#L17), [`Sockets.Block.independent_grid`](lean/Sockets/Pinning.lean#L96), [`Sockets.Block.pin_budget`](lean/Sockets/Pinning.lean#L66) |
| Lemma 11 · Variance with zeros | [`Sockets.log_second`](lean/Sockets/Noise.lean#L20), [`Sockets.Block.delete_sq`](lean/Sockets/Change.lean#L26), [`Sockets.Block.variance`](lean/Sockets/TensorVariance.lean#L60), [`Sockets.Ready.sample_variance`](lean/Sockets/Controlled.lean#L81) |
| Lemma 12 · Disclosure grid | [`Sockets.fluct_grid`](lean/Sockets/GainBudget.lean#L78), [`Sockets.Ready.edge_concentrates`](lean/Sockets/Concentration.lean#L60) |
| Lemma 13 · Uniform replacement | [`Sockets.Ready.panel_bound`](lean/Sockets/Panel.lean#L37), [`Sockets.Ready.panel_gains`](lean/Sockets/Panel.lean#L102), [`Sockets.Ready.mean_edge`](lean/Sockets/Concentration.lean#L94) |
| Lemma 14 · Two increments | [`Sockets.test_witness`](lean/Sockets/Quote.lean#L20), [`Sockets.Ready.balanced`](lean/Sockets/Bridge.lean#L30) |
| Proposition 15 · Lower bound | [`Sockets.wall_slack`](lean/Sockets/Barrier.lean#L22), [`Sockets.wall_curve`](lean/Sockets/Barrier.lean#L45), [`Sockets.Ready.contact`](lean/Sockets/Contact.lean#L42), [`Sockets.Ready.lower`](lean/Sockets/Lower.lean#L35) |
| Lemma 16 · Centered tests | [`Sockets.penalty_witness`](lean/Sockets/Witness.lean#L80) |
| Lemma 17 · Representative insertion | [`Sockets.Buffers.canonical`](lean/Sockets/Canonical.lean#L24), [`Sockets.Canonical.distinct`](lean/Sockets/Canonical.lean#L88), [`Sockets.Canonical.graph`](lean/Sockets/Expansion.lean#L60), [`Sockets.Ready.bill_bound`](lean/Sockets/Prototype.lean#L70) |
| Lemma 18 · Insertion gain and ideal test | [`Sockets.Ready.star_formula`](lean/Sockets/StarQuery.lean#L27), [`Sockets.Ready.mean_test`](lean/Sockets/Ideal.lean#L54), [`Sockets.Ready.centered`](lean/Sockets/Invariant.lean#L86), [`Sockets.Precise.payment`](lean/Sockets/Precise.lean#L54) |
| Lemma 19 · Expected test after insertion | [`Sockets.Retained.matched`](lean/Sockets/Retained.lean#L56), [`Sockets.Ready.stable`](lean/Sockets/Stability.lean#L54), [`Sockets.Ready.precise`](lean/Sockets/Precise.lean#L28), [`Sockets.Precise.mean`](lean/Sockets/Precise.lean#L74). The comparison uses a fixed continuous test and an independent product experiment. |
| Lemma 20 · Summation and upper bound | [`Sockets.Ready.growth`](lean/Sockets/Growth.lean#L25), [`Sockets.Ready.telescoping`](lean/Sockets/Telescope.lean#L25), [`Sockets.Ready.upper`](lean/Sockets/Upper.lean#L42) |
| Lemma 21 · Regrouping | [`Sockets.Profile.Good.recursion`](lean/Sockets/TypedShift.lean#L48), [`Sockets.Profile.Good.objective`](lean/Sockets/TypedShift.lean#L68) |
| Lemma 22 · Entropy conversion | [`Sockets.Profile.Good.entropy_value`](lean/Sockets/TypedEntropy.lean#L62), [`Sockets.Profile.Good.uncertainty_formula`](lean/Sockets/ConditionalEntropy.lean#L41), [`Sockets.Profile.Good.zero_limit`](lean/Sockets/Smoothing.lean#L71). [`Sockets.Profile.Separated.root_cost`](lean/Incidence/Separated.lean#L134), [`Sockets.Profile.Separated.root_entropy`](lean/Incidence/Separated.lean#L141), [`Sockets.Profile.Separated.entropy_value`](lean/Incidence/Separated.lean#L150) give (50) for all laws of the prescribed means, including off the fixed set. |
| Theorem 1 and §11.1 · Measurable outputs | [`Codes.Channel.means_close`](lean/Cells.lean#L43), [`Codes.Channel.uniform_gain`](lean/Modulus.lean#L19), [`Codes.Compare.arbitrary`](lean/MeasurableOutputs.lean#L52), [`Codes.Compare.profiles`](lean/TypedOutputs.lean#L34), [`Codes.Compare.separated`](lean/Incidence/Measurable.lean#L22), [`Codes.Compare.all_channels`](lean/Incidence/Measurable.lean#L78). [`Sockets.Profile.Separated.recursion`](lean/Incidence/Separated.lean#L103), [`Sockets.Profile.Separated.objective`](lean/Incidence/Separated.lean#L116), [`Sockets.Profile.Separated.fixed_iff`](lean/Incidence/Separated.lean#L173), [`Sockets.Profile.Separated.separated_maximum`](lean/Incidence/Separated.lean#L176) identify the exact update and the separated site and factor terms. |
| Corollary 23 · Simple incidence graphs | [`Codes.Simple.eventually_positive`](lean/Positive.lean#L56), [`Codes.Simple.profile`](lean/SimpleLimit.lean#L34), [`Codes.Simple.arbitrary_swap`](lean/Incidence/Condition.lean#L13), [`Codes.Simple.profile_measurable`](lean/Incidence/Condition.lean#L38). The conditional transfer uses an entropy swap bound uniform in the output resolution. |
| Corollary 23 · Measurable observations and codes | [`Codes.Compare.site_channels`](lean/Incidence/Measurable.lean#L47), [`Codes.Compare.simple_channels`](lean/Incidence/SimpleChannels.lean#L18), [`Codes.MET.simple_protograph`](lean/Incidence/SimpleCodes.lean#L16) specialize the limit to site and factor measures, public dither, and symmetric codes. [`Codes.Simple.order_bijective`](lean/Incidence/Orderings.lean#L45), [`Codes.Simple.one_pool_count`](lean/Incidence/Orderings.lean#L96) count socket orderings on each simple graph in one pool. |
| Corollary 23 · Factorial moments | [`Codes.Simple.ParallelPairs.fresh_increment`](lean/Incidence/PairRates.lean#L53), [`Codes.Simple.ParallelPairs.overlap`](lean/Incidence/Overlap.lean#L86), [`Codes.Simple.ParallelPairs.factorial`](lean/Incidence/PairCombinations.lean#L54), [`Codes.Simple.ParallelPairs.moment`](lean/Incidence/PairLimit.lean#L47), [`Codes.Simple.ParallelPairs.remainder`](lean/Incidence/NoPairs.lean#L24), [`Codes.Simple.ParallelPairs.poisson`](lean/Incidence/NoPairs.lean#L63), [`Codes.Simple.ParallelPairs.simple_limit`](lean/Incidence/SimpleProbability.lean#L33), [`Codes.Simple.ParallelPairs.eventually_dense`](lean/Incidence/SimpleProbability.lean#L38). The probability of simplicity tends to exp(−λ), with λ obtained from the ordered target-port counts. |
| §12 · Rounding and comparison | [`Sockets.Thinned.rounded`](lean/Sockets/Thinning.lean#L169), [`Profiles.Population.rounded_conv`](lean/Profiles/Residual.lean#L66), [`Profiles.Includes.couple`](lean/Profiles/Deck.lean#L68), [`Profiles.Population.attained`](lean/Profiles/Attainment.lean#L57) |
| Theorem 24 · Countable profiles | [`Profiles.Statement.profiles`](lean/Profiles/Statement.lean#L30), [`Profiles.Statement.limit`](lean/Profiles/Statement.lean#L17) for deterministic counts. [`Profiles.Observed.likely_iff`](lean/Incidence/InProbability.lean#L38), [`Profiles.Observed.Counts.weighted`](lean/Incidence/ObservedCounts.lean#L59), [`Profiles.Observed.Counts.limit`](lean/Incidence/ObservedCounts.lean#L90), [`Profiles.Observed.observed`](lean/Incidence/ObservedEntropy.lean#L50), [`Profiles.Observed.from_counts`](lean/Incidence/ObservedEntropy.lean#L67), [`Profiles.Observed.rare`](lean/Incidence/RareReports.lean#L52) give convergence in probability, the expectation statements and the rare-report example. |

## Verification record

Lean 4.36.0, Lean4Lean and Nanoda checked the same export of 1,552 theorem roots. Lean4Lean checked 54,313 declarations including dependencies. The [verification record](VERIFICATION.txt) identifies the toolchain, lists each root’s axiom dependencies and records the export digest. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. The export check confirms that every root has a proof term.

| Namespace | Theorem roots |
| --- | ---: |
| Sockets | 336 |
| Profiles | 267 |
| OnePool | 349 |
| Codes.Affine | 15 |
| Codes.BEC | 119 |
| Codes.Channel | 37 |
| Codes.Coding | 19 |
| Codes.Compare | 26 |
| Codes.Cosets | 6 |
| Codes.Density | 178 |
| Codes.MAP | 9 |
| Codes.MET | 22 |
| Codes.Parallel | 27 |
| Codes.Pools | 51 |
| Codes.Simple | 91 |
| **Total** | **1,552** |

The archive includes 507 source modules plus [Release.lean](lean/Release.lean) for imports and [Audit.lean](lean/Audit.lean) for the axiom audit. The public-syndrome theorem belongs to this same export. The source distribution excludes object files, binaries and machine-specific caches.

## Reproduction

Run from the root of the unpacked release. The manifest covers every supplied file except itself. On Linux, `sha256sum -c SHA256SUMS` is equivalent.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
python3 -B checks/run.py
```

The [runner](checks/run.py) compares the three stored outputs, exercises [finite identities](checks/finite_identities.py), checks the 14 printed statements and log metadata against the source, then runs `./build.sh --check`. The build performs three passes in a temporary directory, validates the labels, citations and sequential numbering, and compares the PDF byte for byte. Run `./build.sh` without arguments to replace the PDF after an edit. These checks do not replay kernels.

The finite diagnostics include perspective and ascent inequalities, the common-graph slice, insertion and regrouping, the entropy conversion, 3,906 direct parity computations, asymmetric cosets, simple-lift probabilities, the rare-report example and 117,220 insertion completions. A finite unary model exercises the disclosure cost. The diagnostics are independent checks of examples.

The reference build used TeX Live 2026, pdfTeX 1.40.29, LaTeX 2026-11-01, `amsart` 2.20.6 and Latin Modern. Matching the TeX distribution and fonts matters for byte identity. The bibliography is in the source. The archive link in the paper points to this version on Zenodo.

**Build and audit.** Install Elan and Git. The first run needs network access to fetch the pinned dependencies. The script runs Lake and Lean, then checks the root list and fails on any axiom outside the allowlist. Omit `--cache` when dependencies are already built.

```sh
./lean/verify.sh --cache
```

The [toolchain](lean/lean-toolchain) selects Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The [Lake manifest](lean/lake-manifest.json) pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies.

**Export and replay.** For this step, supply Python 3 and compatible builds of `leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin` in the pinned toolchain's `bin` directory. The checkers must support export format 3.1.0. The script creates one temporary proof export, validates its records, runs all three checkers on it and removes the export. For a first build and replay in one command use `./lean/verify.sh --cache --replay`.

```sh
./lean/verify.sh --replay
```

**AR4JA threshold.** At the lower test point the Lean proof first derives equalities among repeated edges from the fixed-point equations. Its [partition](lean/Incidence/Partition.lean) has 100 terminal boxes. The kernel checks 87 empty boxes, one decoding box and 12 nonpositive upper bounds. The two test points lie strictly inside the reported bracket.

**Independent AR4JA check.** Run `python3 -B checks/ar4ja.py` to reproduce [the certificate output](checks/ar4ja.txt). All calculations use integers in units of 10⁻¹⁵ with outward rounding. At the lower endpoint the script covers the full 15-dimensional cube, intersecting each box with the bounds from 14 monotone updates before testing or bisecting it. Of 467 terminal boxes, 419 are empty, one can contain only the decoding solution by the cutoff in §2.2, and 47 have strictly negative Bethe upper bounds. At the upper endpoint both corners of an invariant box iterate inwards. The site sum at the lower corner minus the check cost at the upper corner gives a strictly positive lower bound after 120 updates. Values are in bits per base copy, with four transmitted bits per copy.

**Finite graph checks.** [The parity script](checks/biparity.py) counts components exactly through three variables on each side, then samples larger matchings with seed 144140. [The lift script](checks/lifts.py) uses binary elimination to check conditional entropies for the three-matchings and punctured parallel-edge examples through five copies. The finite computations are separate from the asymptotic arguments.

To reproduce these outputs, use Python 3.10 or later with its standard library.

```sh
set -eu
out=$(mktemp -d)
for name in ar4ja biparity lifts
do
  python3 -B "checks/$name.py" > "$out/$name.txt"
  cmp "checks/$name.txt" "$out/$name.txt"
done
```

## Citation and rights

Amund S. Erichsen, *Bethe entropy on random lifts and factor graphs with prescribed degrees*, preprint, version 1.0.0, December 2026.
[doi:10.5281/zenodo.25394897](https://doi.org/10.5281/zenodo.25394897) · [GitHub release](https://github.com/aserich/math/releases/tag/sockets-v1.0.0)

Copyright © 2026 Amund S. Erichsen. All rights reserved in the manuscript and LaTeX sources.
The [MIT license](LICENSE-MIT.txt) applies only to the author's Lean source files,
Python scripts and shell scripts. Third-party dependencies retain their own licenses.
