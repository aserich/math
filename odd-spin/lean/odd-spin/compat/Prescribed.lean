-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
/-
Adapted from OpenAI, Family 221, OAI.Probability.DilutedSpin, revision
d8a83e95f2784780115951f4e26343f0de305676. Apache License 2.0, see LICENSE.
Changes December 2026: arbitrary size- and depth-dependent finite prior towers,
spin readouts and measurable random energies. Replace the physical selector
by a normalized score criterion. Source units are identified below.
-/
public import OAI.Probability.DilutedSpin.PhysicalShapeError

@[expose] public section


/-!
Prescribed-tree concentration for a sequence of arbitrary finite hierarchies.

At each grid height L+1 and sample size N, the family can choose its own
finite alphabet, path law and random log weight. In particular these data
may depend on a deterministic optimizing parameter. The random log weight
uses N independent real root variables and an independently marked Poisson
process with arbitrary real marks. The spin readout can use the whole path.
The final theorem `prescribed_trees` only assumes that each normalized
probe deviation tends to zero separately, with the grid fixed.
-/

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open PrescribedTree ConcreteReservoir ReducedTopology Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

structure Family where
  Ω : ℕ → ℕ → Type
  [finite : ∀ L N, Fintype (Ω L N)]
  tower : ∀ L N, KernelTower (Ω L N) (L+1)
  read : ∀ L N, Site N → FinitePath (Ω L N) (L+1) → Spin
  law : ∀ _L N : ℕ, Fin N → Measure ℝ
  [prob : ∀ L N i, IsProbabilityMeasure (law L N i)]
  labels : ℕ → ℕ → Measure ℝ
  [iid : ∀ L N, IsProbabilityMeasure (labels L N)]
  rate : ℕ → ℕ → ℝ≥0
  logWeight : ∀ L N, RootPath ℝ N → (k : ℕ) → RootPath ℝ k → FinitePath (Ω L N) (L+1) → ℝ
  measurable : ∀ L N k y, Measurable (fun z : RootPath ℝ N × RootPath ℝ k =>
    logWeight L N z.1 k z.2 y)

attribute [instance] Family.finite Family.prob Family.iid

noncomputable def base (M : Family) (L N : ℕ) (h : RootPath ℝ N) (k : ℕ)
    (x : RootPath ℝ k) (y : FinitePath (M.Ω L N) (L+1)) : ℝ := M.logWeight L N h k x y

lemma measurable_base (M : Family) (L N k : ℕ) (y : FinitePath (M.Ω L N) (L+1)) :
    Measurable (fun z : RootPath ℝ N × RootPath ℝ k => base M L N z.1 k z.2 y) :=
  M.measurable L N k y

section
variable {K : Type} [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K] [DecidableEq K]
  {A : K → Type} [∀ q, Fintype (A q)] {L : ℕ}
  (ν : Measure (K×ℕ)) [IsProbabilityMeasure ν]
  (Q : (q : K) → Fin (L+1) → FiniteLaw (A q)) (m : Fin (L+1) → ℝ)
  (D E : (q : K) → Spin → FinitePath (A q) (L+1) → ℝ)

noncomputable def probe (M : Family)
    (F : (q : K) → Spin → FinitePath (A q) (L+1) → ℝ) (N : ℕ) (q : K) (v : Site N)
    (x : FinitePath (M.Ω L N) (L+1)) (y : FinitePath (A q) (L+1)) : ℝ :=
  F q (M.read L N v x) y

/-- Mean absolute deviation of the literal path score about its global mean,
normalized by the expected count of this probe type. -/
noncomputable def deviation (M : Family) (j : K×ℕ) (N : ℕ) (u : K×ℕ → ℝ) : ℝ :=
  parameterError (M.law L N) (M.labels L N) (markLaw ν N) (M.rate L N) (scoreRate N)
    (M.tower L N) (fun i => Q i.1.1) m (base M L N) Prod.fst
    (fun i => probeLow i.2) (fun i => probeHigh i.2) (fun i => extractionProbe i.2)
    (fun i => probe M D N i.1.1 i.2) (fun i => probe M E N i.1.1 i.2)
    j u / (ν.real {j}*(scoreRate N:ℝ))


/- Adapted from VertexContinuity.lean. -/

noncomputable def physicalCoefficient (S : PrescribedTree (L+1)) (anchor : S.Leaf)
    (M : Family) (N : ℕ) (u : K×ℕ → ℝ)
    (f : (S.Leaf → FinitePath (M.Ω L N) (L+1)) → ℝ) (q : K) (k : ℕ) : ℝ :=
  covarianceCoefficient (M.law L N) (M.labels L N) (markLaw ν N)
    ((siteLaw N).map (fun v => ((q,0),v))) (M.rate L N) (scoreRate N) S anchor
    (M.tower L N)
    (fun i => Q i.1.1) (Fin.cons 0 m) (base M L N)
    (dictionaryFactor (probe M D N) (probe M E N) u)
    (fun i => probe M D N i.1.1 i.2) (fun i => probe M E N i.1.1 i.2) f k

theorem physical_coefficients_tendsto (S : PrescribedTree (L+1)) (anchor : S.Leaf)
    (M : Family) (Ns : ℕ → ℕ) (us : ℕ → K×ℕ → ℝ)
    (f : (n : ℕ) → (S.Leaf → FinitePath (M.Ω L (Ns n+1)) (L+1)) → ℝ)
    (hm : ∀ l, 0 < m l) (hmono : Monotone m) (hend : m (Fin.last L) = 1)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n x, |f n x| ≤ B)
    (hD : ∀ q σ y, |D q σ y| ≤ 1) (hE : ∀ q σ y, |E q σ y| ≤ 1)
    (hw : ∀ j, 0 < ν.real {j})
    (he : ∀ j, Tendsto (fun n => deviation ν Q m D E M j (Ns n+1) (us n)) atTop (𝓝 0))
    (q : K) (k : ℕ) :
    Tendsto (fun n => physicalCoefficient ν Q m D E S anchor M (Ns n+1) (us n) (f n) q k)
      atTop (𝓝 0) := by
  have hm0 : ∀ l, 0 ≤ m l := fun l => (hm l).le
  have hh (l : Fin (L+1)) : (Fin.cons 0 m : Fin (L+2) → ℝ) l.succ ≠ 0 := by
    simpa only [Fin.cons_succ] using (hm l).ne'
  have hend' : (Fin.cons 0 m : Fin (L+2) → ℝ) (Fin.last (L+1)) = 1 := by
    change m (Fin.last L) = 1
    exact hend
  have hs (n : ℕ) : 0 < scoreRate (Ns n+1) := by
    change 0 < scoreScale (Ns n+1)
    exact Real.rpow_pos_of_pos (by positivity) _
  simp only [physicalCoefficient]
  apply dictionary_coefficients_tendsto
    (fun n => M.law L (Ns n+1)) (fun n => M.labels L (Ns n+1)) ν
    (fun n => siteLaw (Ns n+1)) (fun n => M.rate L (Ns n+1)) (fun n => scoreRate (Ns n+1))
    S anchor (fun n => M.tower L (Ns n+1))
    Q (Fin.cons 0 m) (fun n => base M L (Ns n+1))
    (fun n => probe M D (Ns n+1)) (fun n => probe M E (Ns n+1)) us f
    (fun n => measurable_base M L (Ns n+1)) hh
    (exponent_cons_monotone m hm0 hmono) (exponent_cons_nonneg m hm0) (by simp) hend'
    hB hf (fun n q v x y => hD _ _ _) (fun n q v x y => hE _ _ _) (fun q j => hw (q,j)) hs _ q k
  intro q j
  simpa only [deviation,Fin.cons_succ,markLaw] using he (q,j)

end

/- Adapted from ConcreteHistory.lean. -/
section
variable {L r k : ℕ}

noncomputable def physicalHistoryCovariance (m : Fin (L+1) → ℝ)
    (S : PrescribedTree (L+1)) (anchorLeaf : S.Leaf)
    (M : Family) (N : ℕ) (u : Spec L×ℕ → ℝ)
    (a b : Fin r → Option (Fin k)) (d : Fin r → Fin L) (spinAnchor : Bool)
    (f : (S.Leaf → FinitePath (M.Ω L N) (L+1)) → ℝ) : ℝ :=
  historyCovariance (M.law L N) (M.labels L N)
    (markLaw (weights L) N) (siteLaw N) (M.rate L N) (scoreRate N) S anchorLeaf
    (M.tower L N)
    (Fin.cons 0 m) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (M.read L N) a b d spinAnchor f

lemma physicalHistory_polarization (hk : 0 < k) (m : Fin (L+1) → ℝ)
    (hm : ∀ j, 0 < m j) (hmono : Monotone m) (hend : m (Fin.last L) = 1)
    (S : PrescribedTree (L+1)) (anchorLeaf : S.Leaf)
    (M : Family) (N : ℕ) (u : Spec L×ℕ → ℝ)
    (a b : Fin r → Option (Fin k)) (d : Fin r → Fin L) (spinAnchor : Bool)
    (f : (S.Leaf → FinitePath (M.Ω L N) (L+1)) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    physicalHistoryCovariance m S anchorLeaf M N u a b d spinAnchor f =
      ((k:ℝ)^k / 2^k) * ∑ ε : Fin k → Bool, (∏ j, Polarization.sign (ε j)) *
        physicalCoefficient (weights L) prior m direction anchor S anchorLeaf M N u f
          (polarizedSpec hk ε a b d spinAnchor) k := by
  exact historyCovariance_polarization (M.law L N) (M.labels L N)
    (markLaw (weights L) N) (siteLaw N) (M.rate L N) (scoreRate N) S anchorLeaf
    (M.tower L N)
    (Fin.cons 0 m) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (M.read L N) a b d spinAnchor f
    (measurable_base M L N) (fun j => (hm j).ne')
    (exponent_cons_monotone m (fun j => (hm j).le) hmono)
    (exponent_cons_nonneg m (fun j => (hm j).le)) (by simp) hend hB hf hk

end

/- Adapted from ZeroShape.lean. -/
section
variable {L k : ℕ}

noncomputable def physicalShapeCovariance (m : Fin (L+1) → ℝ)
    (S : PrescribedTree (L+1)) (anchorLeaf : S.Leaf)
    (M : Family) (N : ℕ) (u : Spec L×ℕ → ℝ)
    (F : (Option (Fin k) → Option (Fin k) → ℕ) → ℝ) (spinAnchor : Bool)
    (f : (S.Leaf → FinitePath (M.Ω L N) (L+1)) → ℝ) : ℝ :=
  shapeCovariance (M.law L N) (M.labels L N)
    (markLaw (weights L) N) (siteLaw N) (M.rate L N) (scoreRate N) S anchorLeaf
    (M.tower L N)
    (Fin.cons 0 m) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (M.read L N) F spinAnchor f

lemma physicalShape_expansion (hk : 0 < k) (m : Fin (L+1) → ℝ)
    (hm : ∀ j, 0 < m j) (hmono : Monotone m) (hend : m (Fin.last L) = 1)
    (S : PrescribedTree (L+1)) (anchorLeaf : S.Leaf)
    (M : Family) (N : ℕ) (u : Spec L×ℕ → ℝ)
    (F : (Option (Fin k) → Option (Fin k) → ℕ) → ℝ) (spinAnchor : Bool)
    (f : (S.Leaf → FinitePath (M.Ω L N) (L+1)) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    physicalShapeCovariance m S anchorLeaf M N u F spinAnchor f =
      ∑ s : Finset (SharingIndex L (Option (Fin k))),
        BooleanPolynomial.coefficient (fun y => F (splitFromProfile y)) s *
        physicalHistoryCovariance m S anchorLeaf M N u
          (fun j => (requirementMap s j).1) (fun j => (requirementMap s j).2.1)
          (fun j => (requirementMap s j).2.2) spinAnchor f := by
  exact shapeCovariance_expansion (M.law L N) (M.labels L N)
    (markLaw (weights L) N) (siteLaw N) (M.rate L N) (scoreRate N) S anchorLeaf
    (M.tower L N)
    (Fin.cons 0 m) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (M.read L N) F spinAnchor f
    (measurable_base M L N) (fun j => (hm j).ne')
    (exponent_cons_monotone m (fun j => (hm j).le) hmono)
    (exponent_cons_nonneg m (fun j => (hm j).le)) (by simp) hend hB hf hk

end

/- Adapted from CompleteShapeSelection.lean. -/
section
variable {L : ℕ}

lemma physicalShape_zero (m : Fin (L+1) → ℝ)
    (hm : ∀ j, 0 < m j) (hmono : Monotone m) (hend : m (Fin.last L) = 1)
    (S : PrescribedTree (L+1)) (a : S.Leaf)
    (M : Family) (N : ℕ) (u : Spec L×ℕ → ℝ)
    (F : (Option (Fin 0) → Option (Fin 0) → ℕ) → ℝ) (spinAnchor : Bool)
    (f : (S.Leaf → FinitePath (M.Ω L N) (L+1)) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    physicalShapeCovariance m S a M N u F spinAnchor f =
      F (fun _ _ => L+1) * physicalCoefficient (weights L) prior m direction anchor
        S a M N u f (zeroSpec L spinAnchor) 0 := by
  exact shapeCovariance_zero (M.law L N) (M.labels L N)
    (markLaw (weights L) N) (siteLaw N) (M.rate L N) (scoreRate N) S a
    (M.tower L N)
    (Fin.cons 0 m) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (M.read L N) F spinAnchor f
    (measurable_base M L N) (fun j => (hm j).ne')
    (exponent_cons_monotone m (fun j => (hm j).le) hmono)
    (exponent_cons_nonneg m (fun j => (hm j).le)) (by simp) hend hB hf

end

/- Adapted from PhysicalSingleton.lean. -/
section
variable {L : ℕ}

noncomputable def physicalSingletonEnergy (m : Fin (L+1) → ℝ) (M : Family)
    (N : ℕ) (u : Spec L×ℕ → ℝ) (d : ℕ) : ℝ :=
  ∫ z, rootConditionalEnergy
    (M.tower L N)
    (fun i => prior i.1.1) m (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u) d
    (readVector (M.read L N)) z
    ∂fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N)

noncomputable def singletonOldTest (M : Family) (d : ℕ) (hd : d < L+1) (N : ℕ) :
    ((forkAt (L+1) d hd).Leaf → FinitePath (M.Ω L N) (L+1)) → ℝ :=
  pairOverlap (forkAt (L+1) d hd) (forkAtLeaf (L+1) d hd 0) (forkAtLeaf (L+1) d hd 1)
    (M.read L N)

lemma singletonOldTest_bound (M : Family) (d : ℕ) (hd : d < L+1) (N : ℕ) (x) :
    |singletonOldTest M d hd N x| ≤ 1 := pairOverlap_bound _ _ _ _ _

theorem physical_singleton_bound (m : Fin (L+1) → ℝ) (hm : ∀ j, 0 ≤ m j)
    (hmono : Monotone m) (hend : m (Fin.last L) = 1)
    (M : Family) (N : ℕ) (u : Spec L×ℕ → ℝ) (d : ℕ) (hd : d < L+1) :
    (2*(Fin.cons 0 m : Fin (L+2) → ℝ) ⟨d+1,by omega⟩-(Fin.cons 0 m : Fin (L+2) → ℝ) ⟨d,by omega⟩) *
      physicalSingletonEnergy m M N u d ≤
    ((Fin.cons 0 m : Fin (L+2) → ℝ) ⟨d+1,by omega⟩-(Fin.cons 0 m : Fin (L+2) → ℝ) ⟨d,by omega⟩) +
      physicalShapeCovariance m (forkAt (L+1) d hd) (forkAtLeaf (L+1) d hd 0)
        M N u (pairSplitTest d) true (singletonOldTest M d hd N) := by
  have h := shape_energy_bound (forkAt (L+1) d hd) (forkAtLeaf (L+1) d hd 0)
    (forkAtLeaf (L+1) d hd 1)
    (M.tower L N)
    (Fin.cons 0 m) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (M.read L N) d
    (measurable_base M L N)
    (M.law L N) (M.labels L N) (markLaw (weights L) N)
    (M.rate L N) (scoreRate N) hd (forkAt_split (L+1) d hd 0 1 (by decide))
    (forkAtVertex (L+1) d hd) (forkAt_fresh (L+1) d hd 0) (forkAt_fresh (L+1) d hd 1)
    (fun c hc => forkAt_unique (L+1) d hd c hc)
    (exponent_cons_monotone m hm hmono) (exponent_cons_nonneg m hm) (by simpa using hend)
  rw [forkAt_gamma] at h
  simp only [neg_sub] at h
  exact h

end

/- Adapted from FullCubeConditionalContinuity.lean. -/
section
variable {L : ℕ}

lemma physicalSingletonEnergy_nonneg (m : Fin (L+1) → ℝ) (M : Family)
    (N : ℕ) (u : Spec L×ℕ → ℝ) (d : ℕ) : 0 ≤ physicalSingletonEnergy m M N u d := by
  apply integral_nonneg
  intro z
  exact KernelTower.prefixEnergyAt_nonneg _ _ _ _

end

/- Adapted from MatrixPhysical.lean. -/
section
variable {L k : ℕ}

noncomputable def physicalMatrixCovariance (m : Fin (L+1) → ℝ)
    (S : PrescribedTree (L+1)) (a : S.Leaf) (M : Family)
    (N : ℕ) (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) (q : Option (Fin k) → T.Leaf)
    (f : (S.Leaf → FinitePath (M.Ω L N) (L+1)) → ℝ) : ℝ :=
  matrixRootCovariance
    (fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N))
    (rootAlphabet (Ω := M.Ω L N) (A := fun i : Labels L (Site N) => Alphabet i.1.1)) T S q
    (rootTower (M.tower L N)
      (fun i => prior i.1.1) m (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u))
    (Fin.cons 0 m) (List.ofFn (fun j : Fin k => (some j : Option (Fin k)))).reverse a
    (fun z => spatialProduct (fun _ => rootVector
      (readVector (M.read L N)) z))
    (fun z x => f (fun b => physical (rootArray z.2.2.1 z.2.2.2) (L+1) (S.pathAt b x)))

lemma physicalShape_matrix (hk : 0 < k) (m : Fin (L+1) → ℝ)
    (hm : ∀ j, 0 < m j) (hmono : Monotone m) (hend : m (Fin.last L) = 1)
    (S : PrescribedTree (L+1)) (a : S.Leaf) (M : Family)
    (N : ℕ) (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) (q : Option (Fin k) → T.Leaf)
    (f : (S.Leaf → FinitePath (M.Ω L N) (L+1)) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    physicalShapeCovariance m S a M N u (matrixSplitTest T q) true f =
      physicalMatrixCovariance m S a M N u T q f := by
  exact shapeCovariance_matrix S a
    (M.tower L N)
    (Fin.cons 0 m) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (M.read L N) T q f
    (measurable_base M L N) (fun j => (hm j).ne')
    (exponent_cons_monotone m (fun j => (hm j).le) hmono)
    (exponent_cons_nonneg m (fun j => (hm j).le)) (by simp) hend hB hf
    (M.law L N) (M.labels L N) (markLaw (weights L) N)
    (M.rate L N) (scoreRate N) hk

end

/- Adapted from PhysicalTreeMatrix.lean. -/
section
variable {L k : ℕ}

noncomputable def physicalTreeMatrixCovariance (m : Fin (L+1) → ℝ)
    (S : PrescribedTree (L+1)) (a : S.Leaf) (M : Family)
    (N : ℕ) (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) (q : Option (Fin k) → T.Leaf) : ℝ :=
  matrixRootCovariance
    (fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N))
    (rootAlphabet (Ω := M.Ω L N) (A := fun i : Labels L (Site N) => Alphabet i.1.1)) T S q
    (rootTower (M.tower L N)
      (fun i => prior i.1.1) m (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u))
    (Fin.cons 0 m) (List.ofFn (fun j : Fin k => (some j : Option (Fin k)))).reverse a
    (fun z => spatialProduct (fun _ => rootVector
      (readVector (M.read L N)) z))
    (fun z => treeOverlap S (rootVector
      (readVector (M.read L N)) z))

lemma physicalTreeMatrixCovariance_eq (m : Fin (L+1) → ℝ)
    (S : PrescribedTree (L+1)) (a : S.Leaf) (M : Family)
    (N : ℕ) (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) (q : Option (Fin k) → T.Leaf) :
    physicalTreeMatrixCovariance m S a M N u T q =
      physicalMatrixCovariance m S a M N u T q
        (spatialProduct (fun _ : S.Leaf =>
          readVector (M.read L N))) := by
  unfold physicalTreeMatrixCovariance physicalMatrixCovariance
  congr 1
  funext z x
  rw [treeOverlap_eq_spatialProduct]
  rfl

lemma physicalTreeMatrixCovariance_history (m : Fin (L+1) → ℝ)
    (S : PrescribedTree (L+1)) (a : S.Leaf) (M : Family)
    (N : ℕ) (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) (q : Option (Fin (k+1)) → T.Leaf) :
    physicalTreeMatrixCovariance m S a M N u T q =
      matrixRootCovariance
        (fullRootLaw (M.law L N) (M.labels L N)
          (markLaw (weights L) N) (M.rate L N) (scoreRate N))
        (rootAlphabet (Ω := M.Ω L N) (A := fun i : Labels L (Site N) => Alphabet i.1.1)) T S q
        (rootTower (M.tower L N)
          (fun i => prior i.1.1) m (base M L N)
          (dictionaryFactor (probe M direction N) (probe M anchor N) u))
        (Fin.cons 0 m) (some (Fin.last k)::canonicalMatrixTail k) a
        (fun z => spatialProduct (fun _ => rootVector
          (readVector (M.read L N)) z))
        (fun z => treeOverlap S (rootVector
          (readVector (M.read L N)) z)) := by
  unfold physicalTreeMatrixCovariance
  rw [canonicalMatrixHistory]

end

/- Adapted from PhysicalGridMultileaf.lean. -/
section
variable {α : Type} [Fintype α] [DecidableEq α] {t : ℕ}
attribute [local irreducible] projectionShiftError matrixProjectionError oldProjectionError
    matrixObservableHistory KernelTower.halfTripleDifferenceAt splitProjector

theorem physical_grid_root_multileaf (M : Family) (N H r d : ℕ)
    (u : Spec (H+1+1+r+1+d) × ℕ → ℝ)
    (k : ℕ+) (hk : 2≤(k:ℕ)) (a : α) (C : Fin k → ReducedTopology)
    (e : (j : Fin k) → (C j).Vertex → {j : α // j≠a})
    (Q : α → Fin (H+1+1+r+1+(d+1))) (ha : (Q a).val=r+1+(d+1))
    (had : ∀ j, ReducedTopology.Admissible (C j) (fun v => (Q (e j v)).val) (r+1+(d+1)+1) (r+1+(d+1)+1+H))
    {η : ℝ} (hlarge : 1<η*(H+1+1+r+1+(d+1):ℕ)) (hr : DepthAverage.Regular η Q) :
    let L₀ := H+1+1+r+1+d
    let μ := fullRootLaw (M.law L₀ N) (M.labels L₀ N)
      (markLaw (weights L₀) N) (M.rate L₀ N) (scoreRate N)
    let K := rootTower (M.tower L₀ N)
      (fun i : Labels L₀ (Site N) => prior i.1.1) (gridExponents L₀) (base M L₀ N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    let f := rootVector (readVector (M.read L₀ N))
      (I := Labels L₀ (Site N)) (A := fun i => Alphabet i.1.1) (X := ℝ) (Y := ℝ) (M := N)
    let ht := shiftedFrameHeight H r (d+1)
    let OldChild := fun j => realize (H+1) (r+1+(d+1)+1) (C j) (fun v => (Q (e j v)).val)
    let NewChild := fun j => realize H (r+1+1+(d+1)+1) (C j) (fun v => (Q (e j v)).val+1)
    let OldNode := PrescribedTree.node k OldChild
    let NewNode := PrescribedTree.node k NewChild
    let BaseNode := PrescribedTree.node k (fun j => realize H (r+1+(d+1)+1) (C j) (fun v => (Q (e j v)).val))
    let B := shiftedPrefixDepths (stem BaseNode r) (d+1)
    let S := splitFrame OldNode r (d+1)
    let RawTarget := splitFrame NewNode (r+1) (d+1)
    let Target := heightCast ht RawTarget
    let K' := fun z => kernelHeightCast ht.symm (K z)
    let f' := fun z => vectorHeightCast ht.symm (f z)
    let W := (k:ℝ)*∑ j, Real.sqrt (∫ z, descendantEnergyAt (OldChild j) r (d+1) (K z) (f z) ∂μ)
    let W' := (k:ℝ)*∑ j, Real.sqrt (∫ z, descendantEnergyAt (NewChild j) (r+1) (d+1) (K' z) (f' z) ∂μ)
    let h := fun z => projectionShiftError a C e (K z) (f z) Q
    ∀ (b : OldNode.Leaf) (b' : NewNode.Leaf) (q0 : Option (Fin (t+1)) → RawTarget.Leaf),
      Function.Bijective q0 → q0 none=splitFrameLeaf NewNode (r+1) (d+1) 0 b' →
        q0 (some (Fin.last t))=splitFrameLeaf NewNode (r+1) (d+1) 1 b' →
    let v := some (Fin.last t)
    let cs := canonicalMatrixTail t
    let q := fun j => leafHeightCast ht RawTarget (q0 j)
    let x := splitFrameLeaf OldNode r (d+1) 0 b
    let m := Fin.cons 0 (gridExponents L₀)
    let J := partialKappa Target m (Finset.univ.image q)/
      partialKappa Target m ((insert v ({none}:Finset (Option (Fin (t+1))))).image q)
    ((((d+1:ℕ):ℝ)+2)/((L₀+1:ℕ):ℝ))*(∫ z, shapeEnergyAt (stem OldNode r) (d+1) (K z) (f z) ∂μ) ≤
      2*(2*((L₀+1:ℕ):ℝ)⁻¹ + |physicalTreeMatrixCovariance (gridExponents L₀) S x M N u Target q|/|J|+
        (2*Real.sqrt W'+(∫ z, h z ∂μ))*shiftedCharge B Target S (v::cs).length/|J|+
        pairHistoryMass S m x*(2*Real.sqrt W))+
      ((((d+1:ℕ):ℝ)+2)/((L₀+1:ℕ):ℝ))*(16*W) := by
  dsimp only
  intro b b' q0 hq hu hv
  let L₀ := H+1+1+r+1+d
  have hh := canonical_regular_root_multileaf
    (fullRootLaw (M.law L₀ N) (M.labels L₀ N)
      (markLaw (weights L₀) N) (M.rate L₀ N) (scoreRate N)) H r (d+1) k hk a C e Q ha had hlarge hr
    (M.tower L₀ N)
    (fun i : Labels L₀ (Site N) => prior i.1.1) (gridExponents L₀) (base M L₀ N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (readVector (M.read L₀ N))
    (measurable_base M L₀ N) (readVector_bound _) b b' q0 hq hu hv
  dsimp only at hh
  have hg : grid (H+1+1+r+1+(d+1)) 0 (H+1+1+r+1+(d+1)) =
      Fin.cons 0 (gridExponents L₀) := (gridExponents_cons L₀).symm
  simp only [hg] at hh
  rw [physicalTreeMatrixCovariance_history]
  exact hh

end

/- Adapted from RegularPhysicalShift.lean. -/
section
noncomputable local instance (β : Type) : DecidableEq β := Classical.decEq β
attribute [local irreducible] projectionShiftError

theorem regular_physical_shift_average (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    (η : ℝ) (hlarge : 1<η*(L+1:ℕ)) :
    let μ := fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N)
    let K := rootTower (M.tower L N)
      (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L) (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    let f := rootVector (readVector (M.read L N))
      (I := Labels L (Site N)) (A := fun i => Alphabet i.1.1) (X := ℝ) (Y := ℝ) (M := N)
    DepthAverage.average (regularShapeDomain (.node k hk C) (L+1) η)
      (fun Q => ∫ z, projectionShiftError (some none) C
        (fun j => childBranchCoordinates (hk := hk) j) (K z) (f z) Q ∂μ) ≤
      Real.sqrt (8*((k:ℝ)*(∑ j, (Fintype.card (C j).Vertex:ℝ)*
        (∑ v : (C j).Vertex, (vertexArity (C j) v:ℝ)^2))+(k:ℝ)^2)/(L+1:ℕ)) := by
  dsimp only
  have hh := physical_root_shift_average (some none) C
    (fun j => childBranchCoordinates (hk := hk) j)
    (M.tower L N)
    (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (readVector (M.read L N))
    (measurable_base M L N)
    (fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N))
    (readVector_bound _) (fun j => childBranchCoordinates_injective j)
    η hlarge (regularShapeDomain (.node k hk C) (L+1) η) (by
      intro Q hQ j
      exact ⟨hQ.2.2.2 j, regular_child_branches j hQ.1⟩)
  simpa only [Fintype.card_fin] using hh

end

/- Adapted from PhysicalScheduledStep.lean. -/
section
variable {α : Type} [Fintype α] [DecidableEq α] {t : ℕ}
attribute [local irreducible] projectionShiftError matrixProjectionError oldProjectionError
    matrixObservableHistory KernelTower.halfTripleDifferenceAt splitProjector

theorem physical_grid_scheduled_step (M : Family) (N H r d : ℕ)
    (u : Spec (H+1+1+r+1+d) × ℕ → ℝ)
    (k : ℕ+) (hk : 2≤(k:ℕ)) (a : α) (C : Fin k → ReducedTopology)
    (e : (j : Fin k) → (C j).Vertex → {j : α // j≠a})
    (Q : α → Fin (H+1+1+r+1+(d+1))) (ha : (Q a).val=r+1+(d+1))
    (had : ∀ j, ReducedTopology.Admissible (C j) (fun v => (Q (e j v)).val) (r+1+(d+1)+1) (r+1+(d+1)+1+H))
    {η : ℝ} (hlarge : 1<η*(H+1+1+r+1+(d+1):ℕ)) (hr : DepthAverage.Regular η Q) :
    let L₀ := H+1+1+r+1+d
    let μ := fullRootLaw (M.law L₀ N) (M.labels L₀ N)
      (markLaw (weights L₀) N) (M.rate L₀ N) (scoreRate N)
    let K := rootTower (M.tower L₀ N)
      (fun i : Labels L₀ (Site N) => prior i.1.1) (gridExponents L₀) (base M L₀ N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    let f := rootVector (readVector (M.read L₀ N))
      (I := Labels L₀ (Site N)) (A := fun i => Alphabet i.1.1) (X := ℝ) (Y := ℝ) (M := N)
    let ht := shiftedFrameHeight H r (d+1)
    let OldChild := fun j => realize (H+1) (r+1+(d+1)+1) (C j) (fun v => (Q (e j v)).val)
    let NewChild := fun j => realize H (r+1+1+(d+1)+1) (C j) (fun v => (Q (e j v)).val+1)
    let OldNode := PrescribedTree.node k OldChild
    let NewNode := PrescribedTree.node k NewChild
    let BaseNode := PrescribedTree.node k (fun j => realize H (r+1+(d+1)+1) (C j) (fun v => (Q (e j v)).val))
    let B := shiftedPrefixDepths (stem BaseNode r) (d+1)
    let S := splitFrame OldNode r (d+1)
    let RawTarget := splitFrame NewNode (r+1) (d+1)
    let Target := heightCast ht RawTarget
    let _ := fun z => kernelHeightCast ht.symm (K z)
    let _ := fun z => vectorHeightCast ht.symm (f z)
    let W := (k:ℝ)*∑ j, Real.sqrt (∫ z, scheduledShapeEnergy (L₀+1) (r+1+(d+1)) (C j) (fun v => (Q (e j v)).val) (K z) (f z) ∂μ)
    let W' := (k:ℝ)*∑ j, Real.sqrt (∫ z, scheduledShapeEnergy (L₀+1) (r+1+1+(d+1)) (C j) (fun v => (Q (e j v)).val+1) (K z) (f z) ∂μ)
    let h := fun z => projectionShiftError a C e (K z) (f z) Q
    ∀ (b : OldNode.Leaf) (b' : NewNode.Leaf) (q0 : Option (Fin (t+1)) → RawTarget.Leaf),
      Function.Bijective q0 → q0 none=splitFrameLeaf NewNode (r+1) (d+1) 0 b' →
        q0 (some (Fin.last t))=splitFrameLeaf NewNode (r+1) (d+1) 1 b' →
    let v := some (Fin.last t)
    let cs := canonicalMatrixTail t
    let q := fun j => leafHeightCast ht RawTarget (q0 j)
    let x := splitFrameLeaf OldNode r (d+1) 0 b
    let m := Fin.cons 0 (gridExponents L₀)
    let J := partialKappa Target m (Finset.univ.image q)/
      partialKappa Target m ((insert v ({none}:Finset (Option (Fin (t+1))))).image q)
    ((((d+1:ℕ):ℝ)+2)/((L₀+1:ℕ):ℝ))*(∫ z, scheduledShapeEnergy (L₀+1) (d+1) (.node k hk C) (rootSchedule (r+1+(d+1)) (fun j v => (Q (e j v)).val)) (K z) (f z) ∂μ) ≤
      2*(2*((L₀+1:ℕ):ℝ)⁻¹ + |physicalTreeMatrixCovariance (gridExponents L₀) S x M N u Target q|/|J|+
        (2*Real.sqrt W'+(∫ z, h z ∂μ))*shiftedCharge B Target S (v::cs).length/|J|+
        pairHistoryMass S m x*(2*Real.sqrt W))+
      ((((d+1:ℕ):ℝ)+2)/((L₀+1:ℕ):ℝ))*(16*W) := by
  dsimp only
  intro b b' q0 hq hu hv
  have hh := physical_grid_root_multileaf M N H r d u k hk a C e Q ha had hlarge hr b b' q0 hq hu hv
  dsimp only at hh
  have hQ : ∀ j v, r+1+(d+1)+1≤(Q (e j v)).val := by
    intro j v
    exact admissible_lower (C j) _ (had j) v
  conv_lhs =>
    arg 2
    arg 2
    ext z
    exact scheduledShapeEnergy_node (H+1) r (d+1) k hk C _ hQ _ _
  simp_rw [descendantEnergyAt_eq_scheduled] at hh
  simp only [scheduledShapeEnergy_heightCast] at hh
  exact hh

noncomputable def physicalScheduledEnergy (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (S : ReducedTopology) (Q : Option S.Vertex → Fin (L+1)) : ℝ :=
  ∫ z, scheduledShapeEnergy (L+1) (Q none).val S (fun v => (Q (some v)).val)
    (rootTower (M.tower L N)
      (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L) (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u) z)
    (rootVector (readVector (M.read L N))
      (I := Labels L (Site N)) (A := fun i => Alphabet i.1.1) (X := ℝ) (Y := ℝ) (M := N) z)
    ∂fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N)

lemma physicalScheduledEnergy_nonneg (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (S : ReducedTopology) (Q : Option S.Vertex → Fin (L+1)) :
    0 ≤ physicalScheduledEnergy M N L u S Q :=
  integral_nonneg (fun _ => scheduledShapeEnergy_nonneg _ _ _ _ _)

lemma physicalScheduledEnergy_leaf (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (Q : Option ReducedTopology.leaf.Vertex → Fin (L+1)) :
    physicalScheduledEnergy M N L u .leaf Q=
      physicalSingletonEnergy (gridExponents L) M N u (Q none).val := by
  unfold physicalScheduledEnergy physicalSingletonEnergy rootConditionalEnergy
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => scheduledShapeEnergy_leaf _ (Q none).isLt _ _ _)

noncomputable local instance physicalScheduledStepDecidableEq (carrier : Type) :
    DecidableEq carrier := Classical.decEq carrier

theorem physical_scheduled_child_moment (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) {η : ℝ} (hη : 0<η) (hlarge : 4<η*(L+1:ℕ))
    (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology) (s : Bool) :
    DepthAverage.average (regularShapeDomain (.node k hk C) (L+1) η)
      (fun Q => Real.sqrt ((k:ℝ)*∑ j, Real.sqrt
        (physicalScheduledEnergy M N L u (C j)
          (DepthAverage.coordinateProjection (childCoordinates (hk := hk) j)
            (fun _ => DepthAverage.shiftPerm s) Q)))) ≤
      Real.sqrt ((k:ℝ)*∑ j, Real.sqrt
        (DepthAverage.average (regularShapeDomain (C j) (L+1) (η/2))
          (physicalScheduledEnergy M N L u (C j)))) := by
  exact regular_scheduled_child_moment
    (fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N))
    (rootAlphabet (Ω := M.Ω L N) (A := fun i : Labels L (Site N) => Alphabet i.1.1))
    (rootTower (M.tower L N)
      (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L) (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u))
    (rootVector (readVector (M.read L N)))
    hη hlarge k hk C s

end

/- Adapted from ScheduledEnergyBound.lean. -/
section
noncomputable local instance scheduledEnergyBoundDecidableEq (type : Type) :
    DecidableEq type := Classical.decEq type

lemma physicalScheduledEnergy_le_one (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (S : ReducedTopology) (Q : Option S.Vertex → Fin (L+1)) :
    physicalScheduledEnergy M N L u S Q≤1 := by
  unfold physicalScheduledEnergy
  calc
    _ ≤ ∫ _, (1:ℝ) ∂fullRootLaw (M.law L N) (M.labels L N)
        (markLaw (weights L) N) (M.rate L N) (scoreRate N) := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun _ => scheduledShapeEnergy_nonneg _ _ _ _ _)
      · exact integrable_const _
      · exact Filter.Eventually.of_forall (fun _ => scheduledShapeEnergy_le_one _ _ _ _ _
          (fun _ _ => readVector_bound _ _ _))
    _ = 1 := by simp

end

/- Adapted from RegularNodeEstimates.lean. -/
section
noncomputable local instance regularNodeEstimatesDecidableEq (carrier : Type) :
    DecidableEq carrier := Classical.decEq carrier

noncomputable def physicalChildMass (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    (s : Bool) (Q : Option (ReducedTopology.node k hk C).Vertex → Fin (L+1)) : ℝ :=
  (k:ℝ)*∑ j, Real.sqrt (physicalScheduledEnergy M N L u (C j)
    (DepthAverage.coordinateProjection (childCoordinates (hk := hk) j)
      (fun _ => DepthAverage.shiftPerm s) Q))

lemma physicalChildMass_nonneg (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    (s : Bool) (Q : Option (ReducedTopology.node k hk C).Vertex → Fin (L+1)) :
    0≤physicalChildMass M N L u k hk C s Q := by
  unfold physicalChildMass
  positivity

lemma physicalChildMass_le_square (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    (s : Bool) (Q : Option (ReducedTopology.node k hk C).Vertex → Fin (L+1)) :
    physicalChildMass M N L u k hk C s Q≤(k:ℝ)^2 := by
  unfold physicalChildMass
  calc
    _ ≤ (k:ℝ)*∑ j : Fin k, (1:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      exact (Real.sqrt_le_sqrt (physicalScheduledEnergy_le_one M N L u (C j) _)).trans_eq
        Real.sqrt_one
    _ = _ := by simp; ring

lemma physicalChildMass_le_sqrt (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    (s : Bool) (Q : Option (ReducedTopology.node k hk C).Vertex → Fin (L+1)) :
    physicalChildMass M N L u k hk C s Q ≤
      (k:ℝ)*Real.sqrt (physicalChildMass M N L u k hk C s Q) := by
  have h := Real.sqrt_le_sqrt (physicalChildMass_le_square M N L u k hk C s Q)
  rw [Real.sqrt_sq (by positivity : (0:ℝ)≤k)] at h
  have hm := mul_le_mul_of_nonneg_right h
    (Real.sqrt_nonneg (physicalChildMass M N L u k hk C s Q))
  simpa only [← sq,Real.sq_sqrt (physicalChildMass_nonneg M N L u k hk C s Q)] using hm

noncomputable def physicalNodeShift (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    (Q : Option (ReducedTopology.node k hk C).Vertex → Fin (L+1)) : ℝ :=
  ∫ z, projectionShiftError (some none) C (fun j => childBranchCoordinates (hk := hk) j)
    (rootTower (M.tower L N)
      (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L) (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u) z)
    (rootVector (readVector (M.read L N))
      (I := Labels L (Site N)) (A := fun i => Alphabet i.1.1) (X := ℝ) (Y := ℝ) (M := N) z) Q
    ∂fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N)

lemma physicalNodeShift_nonneg (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    (Q : Option (ReducedTopology.node k hk C).Vertex → Fin (L+1)) :
    0≤physicalNodeShift M N L u k hk C Q :=
  integral_nonneg (fun _ => projectionShiftError_nonneg _ _ _ _ _ _)

lemma physicalNodeShift_average (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    (η : ℝ) (hlarge : 1<η*(L+1:ℕ)) :
    DepthAverage.average (regularShapeDomain (.node k hk C) (L+1) η)
      (physicalNodeShift M N L u k hk C)≤Real.sqrt (nodeShiftBudget k C/(L+1:ℕ)) :=
  regular_physical_shift_average M N L u k hk C η hlarge

end

/- Adapted from RegularNodeProducer.lean. -/
section
noncomputable local instance (β : Type) : DecidableEq β := Classical.decEq β
attribute [local irreducible] projectionShiftError matrixProjectionError oldProjectionError
    matrixObservableHistory KernelTower.halfTripleDifferenceAt splitProjector

theorem regular_node_pointwise (M : Family) (L : ℕ)
    (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    {η : ℝ} (hη : 0<η) (hlarge : 1<η*(L+1:ℕ))
    (Q : Option (ReducedTopology.node k hk C).Vertex → Fin (L+1))
    (hQ : regularShapeDomain (.node k hk C) (L+1) η Q) :
    ∃ (S T : PrescribedTree (L+1)) (a : S.Leaf)
      (q : Option (Fin (2*Fintype.card (ReducedTopology.node k hk C).Leaf-2+1)) → T.Leaf)
      (J : ℝ), ∀ (N : ℕ) (u : Spec L × ℕ → ℝ),
    η*physicalScheduledEnergy M N L u (.node k hk C) Q ≤
      4*((L+1:ℕ):ℝ)⁻¹ +
      2*(|physicalTreeMatrixCovariance (gridExponents L) S a M N u T q|/|J|) +
      4*nodeChargeConstant k hk C η*Real.sqrt (physicalChildMass M N L u k hk C true Q) +
      2*nodeChargeConstant k hk C η*physicalNodeShift M N L u k hk C Q +
      (4*(nodeHistoryBudget k hk C:ℝ)+16*(k:ℝ))*
        Real.sqrt (physicalChildMass M N L u k hk C false Q) := by
  obtain ⟨H,r,d,hL,hd,he,had⟩ := regular_node_frame hη hlarge k hk C Q hQ
  have hL' : L=H+1+1+r+1+d := by omega
  subst L
  let L₀ := H+1+1+r+1+d
  let t := 2*Fintype.card (ReducedTopology.node k hk C).Leaf-2
  let OldNode := PrescribedTree.node k (fun j => realize (H+1) (r+1+(d+1)+1) (C j)
    (fun v => (Q (some (some ⟨j,v⟩))).val))
  let NewNode := PrescribedTree.node k (fun j => realize H (r+1+1+(d+1)+1) (C j)
    (fun v => (Q (some (some ⟨j,v⟩))).val+1))
  let BaseNode := PrescribedTree.node k (fun j => realize H (r+1+(d+1)+1) (C j)
    (fun v => (Q (some (some ⟨j,v⟩))).val))
  let S := splitFrame OldNode r (d+1)
  let RawTarget := splitFrame NewNode (r+1) (d+1)
  let ht := shiftedFrameHeight H r (d+1)
  let T := heightCast ht RawTarget
  obtain ⟨b⟩ := leaf_nonempty OldNode
  have hlabel := delayed_node_protected_labeling H (r+1+(d+1)+1) (r+1) (d+1) k hk C
    (fun j v => (Q (some (some ⟨j,v⟩))).val) had
  dsimp only at hlabel
  rw [show r+1+(d+1)+1+1=r+1+1+(d+1)+1 by omega] at hlabel
  obtain ⟨b',q₀,hq₀,hq₁⟩ := hlabel
  let q : Option (Fin (t+1)) → T.Leaf := fun i => leafHeightCast ht RawTarget (q₀ i)
  let a : S.Leaf := splitFrameLeaf OldNode r (d+1) 0 b
  let v : Option (Fin (t+1)) := some (Fin.last t)
  let m : Fin (L₀+2) → ℝ := Fin.cons 0 (gridExponents L₀)
  let J := partialKappa T m (Finset.univ.image q)/partialKappa T m ((insert v ({none}:Finset _)).image q)
  refine ⟨S,T,a,q,J,?_⟩
  intro N u
  have hstep := physical_grid_scheduled_step M N H r d u k hk (some none) C
    (fun j => childBranchCoordinates (hk := hk) j) Q he had hlarge hQ.1
    b b' q₀ q₀.bijective hq₀ hq₁
  dsimp only at hstep
  have hroom := DepthAverage.regular_room hlarge hQ.1
  have hrot (i : Option (ReducedTopology.node k hk C).Vertex) :
      ((finRotate (L₀+1)) (Q i)).val=(Q i).val+1 :=
    DepthAverage.rotate_val_of_room _ (hroom i)
  have hparent : (fun v => (Q (some v)).val) =
      rootSchedule (hk := hk) (r+1+(d+1)) (fun j v => (Q (some (some ⟨j,v⟩))).val) := by
    funext v
    cases v with
    | none => exact he
    | some v => rfl
  have henergy : physicalScheduledEnergy M N L₀ u (.node k hk C) Q =
      ∫ z, scheduledShapeEnergy (L₀+1) (d+1) (.node k hk C)
        (rootSchedule (r+1+(d+1)) (fun j v => (Q (some (some ⟨j,v⟩))).val))
        (rootTower (M.tower L₀ N)
          (fun i : Labels L₀ (Site N) => prior i.1.1) (gridExponents L₀) (base M L₀ N)
          (dictionaryFactor (probe M direction N) (probe M anchor N) u) z)
        (rootVector (readVector (M.read L₀ N))
          (I := Labels L₀ (Site N)) (A := fun i => Alphabet i.1.1) (X := ℝ) (Y := ℝ) (M := N) z)
        ∂fullRootLaw (M.law L₀ N) (M.labels L₀ N)
          (markLaw (weights L₀) N) (M.rate L₀ N) (scoreRate N) := by
    unfold physicalScheduledEnergy
    rw [hd,hparent]
  have hchild (s : Bool) : physicalChildMass M N L₀ u k hk C s Q =
      (k:ℝ)*∑ j, Real.sqrt (∫ z, scheduledShapeEnergy (L₀+1)
        (r+1+(d+1)+(if s then 1 else 0)) (C j)
        (fun v => (Q (some (some ⟨j,v⟩))).val+(if s then 1 else 0))
        (rootTower (M.tower L₀ N)
          (fun i : Labels L₀ (Site N) => prior i.1.1) (gridExponents L₀) (base M L₀ N)
          (dictionaryFactor (probe M direction N) (probe M anchor N) u) z)
        (rootVector (readVector (M.read L₀ N))
          (I := Labels L₀ (Site N)) (A := fun i => Alphabet i.1.1) (X := ℝ) (Y := ℝ) (M := N) z)
        ∂fullRootLaw (M.law L₀ N) (M.labels L₀ N)
          (markLaw (weights L₀) N) (M.rate L₀ N) (scoreRate N)) := by
    cases s <;> simp only [physicalChildMass,physicalScheduledEnergy,
      DepthAverage.coordinateProjection,childCoordinates,DepthAverage.shiftPerm,
      Bool.false_eq_true,ite_false,ite_true,Equiv.refl_apply,hrot,
      he,Nat.add_zero]
  have hold := hchild false
  have hnew := hchild true
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at hold
  simp only [ite_true,show r+1+(d+1)+1=r+1+1+(d+1) by omega] at hnew
  have hg : m = grid (L₀+1) 0 (L₀+1) := gridExponents_cons L₀
  have hbij : Function.Bijective q := (leafHeightCast_bijective ht RawTarget).comp q₀.bijective
  have hfirst : η≤((d+1+r+2:ℕ):ℝ)/((H+1+1+r+1+(d+1):ℕ):ℝ) := by
    have hx := (hQ.1.1 (some none)).1.le
    dsimp only [DepthAverage.normalized] at hx
    rw [he] at hx
    exact hx.trans (div_le_div_of_nonneg_right (by exact_mod_cast (show r+1+(d+1)≤d+1+r+2 by omega)) (by positivity))
  have hcharge := node_frame_charge_uniform H r (d+1) k hk (some none) C
    (fun j => childBranchCoordinates (hk := hk) j) Q had hη hfirst q hbij none v (by simp [v])
  have hpair : pairHistoryMass S m a ≤ (nodeHistoryBudget k hk C:ℝ) := by
    rw [hg,pairHistoryMass_grid (L := L₀+1) (by omega) S a]
    dsimp only [S]
    rw [leaves_splitFrame,node_old_realize_leaves H (r+1+(d+1)+1) k hk C _ had]
    unfold nodeHistoryBudget
    push_cast
    linarith
  have hc : η≤(((d+1:ℕ):ℝ)+2)/((L₀+1:ℕ):ℝ) := by
    have hx := (hQ.1.1 none).1.le
    dsimp only [DepthAverage.normalized] at hx
    rw [hd] at hx
    exact hx.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hc1 : (((d+1:ℕ):ℝ)+2)/((L₀+1:ℕ):ℝ)≤1 := by
    apply (div_le_one (by positivity)).mpr
    dsimp only [L₀]
    push_cast
    linarith
  change _ ≤ 2*(2*((L₀+1:ℕ):ℝ)⁻¹+
      |physicalTreeMatrixCovariance (gridExponents L₀) S a M N u T q|/|J|+
      (2*Real.sqrt _ + physicalNodeShift M N L₀ u k hk C Q)*
        shiftedCharge (shiftedPrefixDepths (stem BaseNode r) (d+1)) T S
          (v::canonicalMatrixTail t).length/|J|+
      pairHistoryMass S m a*(2*Real.sqrt _)) + _ at hstep
  dsimp only [childBranchCoordinates] at hstep
  rw [← henergy,← hold,← hnew] at hstep
  rw [List.length_cons,canonicalMatrixTail_length] at hstep
  have hcharge' : shiftedCharge (shiftedPrefixDepths (stem BaseNode r) (d+1)) T S (t+1)/|J| ≤
      nodeChargeConstant k hk C η := by
    simp only [J,hg]
    convert hcharge using 1
    dsimp only [childBranchCoordinates,BaseNode,T,S,t,RawTarget,NewNode,OldNode,L₀]
    congr 4
  have hs := multileaf_scalar_bound
    (δ := ((L₀+1:ℕ):ℝ)⁻¹)
    (err := |physicalTreeMatrixCovariance (gridExponents L₀) S a M N u T q|/|J|)
    (w' := physicalChildMass M N L₀ u k hk C true Q) hc hc1
    (physicalScheduledEnergy_nonneg M N L₀ u _ Q)
    (physicalChildMass_nonneg M N L₀ u k hk C false Q)
    (physicalNodeShift_nonneg M N L₀ u k hk C Q) hcharge' hpair
    (physicalChildMass_le_sqrt M N L₀ u k hk C false Q) (by
      convert hstep using 1
      ring)
  exact hs

end

/- Adapted from RegularNodeAverage.lean. -/
section
noncomputable local instance regularNodeAverageDecidableEq (carrier : Type) :
    DecidableEq carrier := Classical.decEq carrier

noncomputable def physicalShapeAverage (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (S : ReducedTopology) (η : ℝ) : ℝ :=
  DepthAverage.average (regularShapeDomain S (L+1) η)
    (physicalScheduledEnergy M N L u S)

lemma physicalShapeAverage_nonneg (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (S : ReducedTopology) (η : ℝ) :
    0≤physicalShapeAverage M N L u S η :=
  DepthAverage.average_nonneg _ _ (physicalScheduledEnergy_nonneg M N L u S)

lemma physicalShapeAverage_le_one (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (S : ReducedTopology) (η : ℝ) :
    physicalShapeAverage M N L u S η≤1 :=
  DepthAverage.average_le_const _ _ zero_le_one
    (fun Q _ => physicalScheduledEnergy_le_one M N L u S Q)

noncomputable def physicalChildrenAverage (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (k : ℕ+) (C : Fin k → ReducedTopology) (η : ℝ) : ℝ :=
  Real.sqrt ((k:ℝ)*∑ j, Real.sqrt (physicalShapeAverage M N L u (C j) (η/2)))

lemma physicalChildMass_average (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    {η : ℝ} (hη : 0<η) (hlarge : 4<η*(L+1:ℕ)) (s : Bool) :
    DepthAverage.average (regularShapeDomain (.node k hk C) (L+1) η)
      (fun Q => Real.sqrt (physicalChildMass M N L u k hk C s Q))≤
      physicalChildrenAverage M N L u k C η :=
  physical_scheduled_child_moment M N L u hη hlarge k hk C s

lemma regular_node_average_inequality (M : Family) (N L : ℕ)
    (u : Spec L × ℕ → ℝ) (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    {η : ℝ} (hη : 0<η) (hlarge : 4<η*(L+1:ℕ))
    (S T : (Option (ReducedTopology.node k hk C).Vertex → Fin (L+1)) → PrescribedTree (L+1))
    (a : (Q : Option (ReducedTopology.node k hk C).Vertex → Fin (L+1)) → (S Q).Leaf)
    (q : (Q : Option (ReducedTopology.node k hk C).Vertex → Fin (L+1)) →
      Option (Fin (2*Fintype.card (ReducedTopology.node k hk C).Leaf-2+1)) → (T Q).Leaf)
    (J : (Option (ReducedTopology.node k hk C).Vertex → Fin (L+1)) → ℝ)
    (hpoint : ∀ Q, regularShapeDomain (.node k hk C) (L+1) η Q →
      η*physicalScheduledEnergy M N L u (.node k hk C) Q ≤
        4*((L+1:ℕ):ℝ)⁻¹ +
        2*(|physicalTreeMatrixCovariance (gridExponents L) (S Q) (a Q) M N u (T Q) (q Q)|/|J Q|) +
        4*nodeChargeConstant k hk C η*Real.sqrt (physicalChildMass M N L u k hk C true Q) +
        2*nodeChargeConstant k hk C η*physicalNodeShift M N L u k hk C Q +
        (4*(nodeHistoryBudget k hk C:ℝ)+16*(k:ℝ))*
          Real.sqrt (physicalChildMass M N L u k hk C false Q)) :
    η*physicalShapeAverage M N L u (.node k hk C) η ≤
      4*((L+1:ℕ):ℝ)⁻¹ +
      2*DepthAverage.average (regularShapeDomain (.node k hk C) (L+1) η) (fun Q =>
        |physicalTreeMatrixCovariance (gridExponents L) (S Q) (a Q) M N u (T Q) (q Q)|/|J Q|) +
      (4*nodeChargeConstant k hk C η+4*(nodeHistoryBudget k hk C:ℝ)+16*(k:ℝ))*
        physicalChildrenAverage M N L u k C η +
      2*nodeChargeConstant k hk C η*Real.sqrt (nodeShiftBudget k C/(L+1:ℕ)) := by
  have hc (s : Bool) := physicalChildMass_average M N L u k hk C hη hlarge s
  have hs := physicalNodeShift_average M N L u k hk C η (by linarith)
  have hb := averaged_multileaf_scalar_bound
    (regularShapeDomain (.node k hk C) (L+1) η)
    (physicalScheduledEnergy M N L u (.node k hk C))
    (fun Q => |physicalTreeMatrixCovariance (gridExponents L) (S Q) (a Q) M N u (T Q) (q Q)|/|J Q|)
    (fun Q => Real.sqrt (physicalChildMass M N L u k hk C false Q))
    (fun Q => Real.sqrt (physicalChildMass M N L u k hk C true Q))
    (physicalNodeShift M N L u k hk C)
    (η := η) (δ := ((L+1:ℕ):ℝ)⁻¹) (K := nodeChargeConstant k hk C η)
    (P := (nodeHistoryBudget k hk C:ℝ)) (k := (k:ℝ))
    (B := physicalChildrenAverage M N L u k C η)
    (B' := Real.sqrt (nodeShiftBudget k C/(L+1:ℕ)))
    (by positivity) (nodeChargeConstant_nonneg k hk C hη) (by positivity) (by positivity)
    hpoint (hc false) (hc true) hs
  convert hb using 1
  dsimp only [physicalShapeAverage]
  congr 3

theorem regular_node_average (M : Family) (L : ℕ)
    (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    {η : ℝ} (hη : 0<η) (hlarge : 4<η*(L+1:ℕ)) :
    let α := Option (ReducedTopology.node k hk C).Vertex
    let t := 2*Fintype.card (ReducedTopology.node k hk C).Leaf-2+1
    ∃ (S T : (α → Fin (L+1)) → PrescribedTree (L+1))
      (a : (Q : α → Fin (L+1)) → (S Q).Leaf)
      (q : (Q : α → Fin (L+1)) → Option (Fin t) → (T Q).Leaf)
      (J : (α → Fin (L+1)) → ℝ), ∀ (N : ℕ) (u : Spec L × ℕ → ℝ),
    η*physicalShapeAverage M N L u (.node k hk C) η ≤
      4*((L+1:ℕ):ℝ)⁻¹ +
      2*DepthAverage.average (regularShapeDomain (.node k hk C) (L+1) η) (fun Q =>
        |physicalTreeMatrixCovariance (gridExponents L) (S Q) (a Q) M N u (T Q) (q Q)|/|J Q|) +
      (4*nodeChargeConstant k hk C η+4*(nodeHistoryBudget k hk C:ℝ)+16*(k:ℝ))*
        physicalChildrenAverage M N L u k C η +
      2*nodeChargeConstant k hk C η*Real.sqrt (nodeShiftBudget k C/(L+1:ℕ)) := by
  classical
  dsimp only
  let D := regularShapeDomain (.node k hk C) (L+1) η
  have hpoint (Q : Option (ReducedTopology.node k hk C).Vertex → Fin (L+1)) :
      ∃ (S T : PrescribedTree (L+1)) (a : S.Leaf)
        (q : Option (Fin (2*Fintype.card (ReducedTopology.node k hk C).Leaf-2+1)) → T.Leaf)
        (J : ℝ), ∀ N u, D Q →
      η*physicalScheduledEnergy M N L u (.node k hk C) Q ≤
        4*((L+1:ℕ):ℝ)⁻¹ +
        2*(|physicalTreeMatrixCovariance (gridExponents L) S a M N u T q|/|J|) +
        4*nodeChargeConstant k hk C η*Real.sqrt (physicalChildMass M N L u k hk C true Q) +
        2*nodeChargeConstant k hk C η*physicalNodeShift M N L u k hk C Q +
        (4*(nodeHistoryBudget k hk C:ℝ)+16*(k:ℝ))*
          Real.sqrt (physicalChildMass M N L u k hk C false Q) := by
    by_cases hQ : D Q
    · obtain ⟨S,T,a,q,J,h⟩ := regular_node_pointwise M L k hk C hη (by linarith) Q hQ
      exact ⟨S,T,a,q,J,fun N u _ => h N u⟩
    · exact ⟨single (L+1),single (L+1),singleLeaf (L+1),fun _ => singleLeaf (L+1),1,
        fun _ _ h => (hQ h).elim⟩
  choose S T a q J hpoint using hpoint
  refine ⟨S,T,a,q,J,?_⟩
  intro N u
  exact regular_node_average_inequality M N L u k hk C hη hlarge S T a q J
    (hpoint · N u)

end

/- Adapted from RegularCovarianceLimit.lean. -/
section
noncomputable local instance regularCovarianceLimitDecidableEq (valueType : Type) :
    DecidableEq valueType := Classical.decEq valueType
variable {L : ℕ}

structure ScheduledControl (M : Family) (L : ℕ)
    (Ns : ℕ → ℕ) (us : ℕ → Spec L×ℕ → ℝ) : Prop where
  singleton : ∀ η : ℝ, 0<η → ∀ t : ℝ, 0<t → ∀ᶠ n in atTop,
    physicalShapeAverage M (Ns n+1) L (us n) .leaf η≤((L+1:ℕ):ℝ)⁻¹/η+t
  matrix : ∀ (α : Type) [Fintype α] [DecidableEq α]
    (D : (α → Fin (L+1)) → Prop)
    (S T : (α → Fin (L+1)) → PrescribedTree (L+1))
    (a : (Q : α → Fin (L+1)) → (S Q).Leaf)
    (k : (α → Fin (L+1)) → ℕ), (∀ Q, 0<k Q) →
    ∀ (q : (Q : α → Fin (L+1)) → Option (Fin (k Q)) → (T Q).Leaf)
      (denom : (α → Fin (L+1)) → ℝ),
    Tendsto (fun n => DepthAverage.average D (fun Q =>
      |physicalTreeMatrixCovariance (gridExponents L) (S Q) (a Q) M
        (Ns n+1) (us n) (T Q) (q Q)|/|denom Q|)) atTop (𝓝 0)

noncomputable def physicalShapeLimsup (M : Family) (L : ℕ)
    (Ns : ℕ → ℕ) (us : ℕ → Spec L×ℕ → ℝ) (S : ReducedTopology) (η : ℝ) : ℝ :=
  limsup (fun n => physicalShapeAverage M (Ns n+1) L (us n) S η) atTop

lemma physicalShapeLimsup_nonneg (M : Family) (L : ℕ)
    (Ns : ℕ → ℕ) (us : ℕ → Spec L×ℕ → ℝ) (S : ReducedTopology) (η : ℝ) :
    0≤physicalShapeLimsup M L Ns us S η :=
  unit_limsup_nonneg (fun n => physicalShapeAverage_nonneg M (Ns n+1) L (us n) S η)
    (fun n => physicalShapeAverage_le_one M (Ns n+1) L (us n) S η)

lemma physicalShapeLimsup_leaf {M : Family}
    {Ns : ℕ → ℕ} {us : ℕ → Spec L×ℕ → ℝ} (h : ScheduledControl M L Ns us)
    {η : ℝ} (hη : 0<η) :
    physicalShapeLimsup M L Ns us .leaf η≤((L+1:ℕ):ℝ)⁻¹/η := by
  apply le_of_forall_pos_le_add
  intro t ht
  exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge
    ((Eventually.of_forall (fun n => physicalShapeAverage_nonneg M (Ns n+1) L (us n) .leaf η)).frequently))
    (h.singleton η hη t ht)

theorem physicalShapeLimsup_node {M : Family}
    {Ns : ℕ → ℕ} {us : ℕ → Spec L×ℕ → ℝ} (h : ScheduledControl M L Ns us)
    (k : ℕ+) (hk : 2≤(k:ℕ)) (C : Fin k → ReducedTopology)
    {η : ℝ} (hη : 0<η) (hlarge : 4<η*(L+1:ℕ)) :
    η*physicalShapeLimsup M L Ns us (.node k hk C) η ≤
      4*((L+1:ℕ):ℝ)⁻¹ +
      2*nodeChargeConstant k hk C η*Real.sqrt (nodeShiftBudget k C/(L+1:ℕ)) +
      (4*nodeChargeConstant k hk C η+4*(nodeHistoryBudget k hk C:ℝ)+16*(k:ℝ))*
        Real.sqrt ((k:ℝ)*∑ j, Real.sqrt (physicalShapeLimsup M L Ns us (C j) (η/2))) := by
  obtain ⟨S,T,a,q,J,hav⟩ := regular_node_average M L k hk C hη hlarge
  have he := h.matrix (Option (ReducedTopology.node k hk C).Vertex)
    (regularShapeDomain (.node k hk C) (L+1) η) S T a
    (fun _ => 2*Fintype.card (ReducedTopology.node k hk C).Leaf-2+1) (fun _ => by omega) q J
  have hK := nodeChargeConstant_nonneg k hk C hη
  apply limsup_finite_sqrt_bound
    (fun n => physicalShapeAverage M (Ns n+1) L (us n) (.node k hk C) η)
    _ (fun j n => physicalShapeAverage M (Ns n+1) L (us n) (C j) (η/2))
    hη (by positivity) (by positivity)
    (fun n => physicalShapeAverage_nonneg M (Ns n+1) L (us n) _ η)
    (fun n => physicalShapeAverage_le_one M (Ns n+1) L (us n) _ η)
    (fun j n => physicalShapeAverage_le_one M (Ns n+1) L (us n) (C j) (η/2)) he
  intro n
  have hh := hav (Ns n+1) (us n)
  dsimp only [physicalChildrenAverage] at hh
  linarith only [hh]

end

/- Adapted from RegularCovarianceConvergence.lean. -/
section
noncomputable local instance regularCovarianceConvergenceDecidableEq (carrier : Type) :
    DecidableEq carrier := Classical.decEq carrier

theorem physicalShapeLimsup_tendsto (M : Family)
    (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Spec L×ℕ → ℝ)
    (hcontrol : ∀ L, ScheduledControl M L (Ns L) (us L))
    (S : ReducedTopology) {η : ℝ} (hη : 0<η) :
    Tendsto (fun L => physicalShapeLimsup M L (Ns L) (us L) S η) atTop (𝓝 0) := by
  induction S generalizing η with
  | leaf =>
    apply squeeze_zero (fun L => physicalShapeLimsup_nonneg M L (Ns L) (us L) .leaf η)
      (fun L => physicalShapeLimsup_leaf (hcontrol L) hη)
    simpa using grid_inverse_tendsto.div_const η
  | node k hk C ih =>
    let B := 4*nodeChargeConstant k hk C η+4*(nodeHistoryBudget k hk C:ℝ)+16*(k:ℝ)
    let RHS (L : ℕ) := (4*((L+1:ℕ):ℝ)⁻¹+
      2*nodeChargeConstant k hk C η*Real.sqrt (nodeShiftBudget k C/(L+1:ℕ))+
      B*Real.sqrt ((k:ℝ)*∑ j, Real.sqrt (physicalShapeLimsup M L (Ns L) (us L) (C j) (η/2))))/η
    have hsum : Tendsto (fun L => ∑ j, Real.sqrt
        (physicalShapeLimsup M L (Ns L) (us L) (C j) (η/2))) atTop (𝓝 0) := by
      have hh := tendsto_finsetSum (Finset.univ : Finset (Fin k)) (fun j _ =>
        (ih j (half_pos hη)).sqrt)
      simpa using hh
    have hshift : Tendsto (fun L : ℕ => Real.sqrt (nodeShiftBudget k C/(L+1:ℕ))) atTop (𝓝 0) := by
      have hh := (grid_inverse_tendsto.const_mul (nodeShiftBudget k C)).sqrt
      simpa [div_eq_mul_inv] using hh
    have hR : Tendsto RHS atTop (𝓝 0) := by
      have hh := (((grid_inverse_tendsto.const_mul 4).add
        (hshift.const_mul (2*nodeChargeConstant k hk C η))).add
        (((hsum.const_mul (k:ℝ)).sqrt).const_mul B)).div_const η
      simpa [RHS] using hh
    apply squeeze_zero' (Eventually.of_forall (fun L =>
      physicalShapeLimsup_nonneg M L (Ns L) (us L) (.node k hk C) η)) _ hR
    filter_upwards [eventually_large_grid hη] with L hL
    apply (le_div_iff₀ hη).mpr
    rw [mul_comm]
    exact physicalShapeLimsup_node (hcontrol L) k hk C hη hL

end

/- Adapted from FullRegularSelection.lean. -/
section
noncomputable local instance fullRegularSelectionDecidableEq (β : Type) :
    DecidableEq β := Classical.decEq β
variable {L : ℕ}

structure FullShapeControl (M : Family) (L : ℕ)
    (Ns : ℕ → ℕ) (us : ℕ → Spec L×ℕ → ℝ) : Prop where
  shape : ∀ (S : PrescribedTree (L+1)) (a : S.Leaf)
    (f : (n : ℕ) → (S.Leaf → FinitePath (M.Ω L (Ns n+1)) (L+1)) → ℝ)
    (B : ℝ), 0≤B → (∀ n x, |f n x|≤B) →
    ∀ (k : ℕ) (F : (Option (Fin k) → Option (Fin k) → ℕ) → ℝ) (spinAnchor : Bool),
    Tendsto (fun n => physicalShapeCovariance (gridExponents L) S a M
      (Ns n+1) (us n) F spinAnchor (f n)) atTop (𝓝 0)

lemma FullShapeControl.matrix {M : Family}
    {Ns : ℕ → ℕ} {us : ℕ → Spec L×ℕ → ℝ} (h : FullShapeControl M L Ns us)
    (S : PrescribedTree (L+1)) (a : S.Leaf) (k : ℕ) (hk : 0<k)
    (T : PrescribedTree (L+1)) (q : Option (Fin k) → T.Leaf) :
    Tendsto (fun n => physicalTreeMatrixCovariance (gridExponents L) S a M
      (Ns n+1) (us n) T q) atTop (𝓝 0) := by
  let F := fun n => spatialProduct (fun _ : S.Leaf =>
    readVector (M.read L (Ns n+1)))
  have hF : ∀ n x, |F n x|≤1 := fun n x => spatialProduct_bound _
    (fun _ y i => readVector_bound _ y i) x
  have hs := h.shape S a F 1 (by norm_num) hF k (matrixSplitTest T q) true
  have he (n : ℕ) :
      physicalShapeCovariance (gridExponents L) S a M (Ns n+1) (us n)
        (matrixSplitTest T q) true (F n) =
        physicalTreeMatrixCovariance (gridExponents L) S a M (Ns n+1) (us n) T q := by
    rw [physicalShape_matrix hk (gridExponents L) (gridExponents_pos L)
      (gridExponents_mono L) (gridExponents_last L) S a M _ _ T q _
      (by norm_num : (0:ℝ)≤1) (hF n)]
    exact (physicalTreeMatrixCovariance_eq (gridExponents L) S a M _ _ T q).symm
  simpa only [he] using hs

lemma FullShapeControl.singleton_energy {M : Family}
    {Ns : ℕ → ℕ} {us : ℕ → Spec L×ℕ → ℝ} (h : FullShapeControl M L Ns us)
    (d : ℕ) (hd : d<L+1) {t : ℝ} (ht : 0<t) :
    ∀ᶠ n in atTop,
      (2*(Fin.cons 0 (gridExponents L) : Fin (L+2) → ℝ) ⟨d+1,by omega⟩-
        (Fin.cons 0 (gridExponents L) : Fin (L+2) → ℝ) ⟨d,by omega⟩) *
        physicalSingletonEnergy (gridExponents L) M (Ns n+1) (us n) d ≤
      ((Fin.cons 0 (gridExponents L) : Fin (L+2) → ℝ) ⟨d+1,by omega⟩-
        (Fin.cons 0 (gridExponents L) : Fin (L+2) → ℝ) ⟨d,by omega⟩)+t := by
  have hlim := h.shape (forkAt (L+1) d hd) (forkAtLeaf (L+1) d hd 0)
    (fun n => singletonOldTest M d hd (Ns n+1)) 1 (by norm_num)
    (fun n x => singletonOldTest_bound M d hd (Ns n+1) x) 1 (pairSplitTest d) true
  have hsmall : ∀ᶠ n in atTop, physicalShapeCovariance (gridExponents L) (forkAt (L+1) d hd)
      (forkAtLeaf (L+1) d hd 0) M (Ns n+1) (us n) (pairSplitTest d) true
      (singletonOldTest M d hd (Ns n+1)) < t := (tendsto_order.1 hlim).2 t ht
  filter_upwards [hsmall] with n hn
  exact (physical_singleton_bound (gridExponents L) (fun j => (gridExponents_pos L j).le)
    (gridExponents_mono L) (gridExponents_last L) M (Ns n+1) (us n) d hd).trans
    (add_le_add le_rfl hn.le)

lemma FullShapeControl.singleton_regular {M : Family}
    {Ns : ℕ → ℕ} {us : ℕ → Spec L×ℕ → ℝ} (h : FullShapeControl M L Ns us)
    {η t : ℝ} (hη : 0<η) (ht : 0<t) : ∀ᶠ n in atTop,
    ∀ d ∈ regularSingletonDepths L η,
      physicalSingletonEnergy (gridExponents L) M (Ns n+1) (us n) d≤((L+1:ℕ):ℝ)⁻¹/η+t := by
  apply (Filter.eventually_all_finset _).mpr
  intro d hd
  have hreg := (Finset.mem_filter.mp hd).2.1
  have hs := h.singleton_energy d d.isLt (mul_pos hη ht)
  filter_upwards [hs] with n hn
  rw [gridExponents_cons] at hn
  have hcoef : η≤2*grid (L+1) 0 (L+1) ⟨d.val+1,by omega⟩-
      grid (L+1) 0 (L+1) ⟨d.val,by omega⟩ := by
    simp only [grid,Nat.zero_add,Nat.cast_add,Nat.cast_one,add_div]
    have hx : 0≤(1:ℝ)/((L+1:ℕ):ℝ) := by positivity
    change η<(d.val:ℝ)/((L+1:ℕ):ℝ) at hreg
    simp only [Nat.cast_add,Nat.cast_one] at hreg hx
    linarith
  have hstep : grid (L+1) 0 (L+1) ⟨d.val+1,by omega⟩-
      grid (L+1) 0 (L+1) ⟨d.val,by omega⟩=((L+1:ℕ):ℝ)⁻¹ := by
    simp [grid,Nat.cast_add,add_div]
  rw [hstep] at hn
  have hen := physicalSingletonEnergy_nonneg (gridExponents L) M (Ns n+1) (us n) d
  have hx : η*physicalSingletonEnergy (gridExponents L) M (Ns n+1) (us n) d≤
      ((L+1:ℕ):ℝ)⁻¹+η*t := (mul_le_mul_of_nonneg_right hcoef hen).trans hn
  calc
    _ ≤ (((L+1:ℕ):ℝ)⁻¹+η*t)/η := (le_div_iff₀ hη).mpr (by nlinarith [hx])
    _ = _ := by rw [add_div,mul_div_cancel_left₀ t (ne_of_gt hη)]

lemma physicalShapeAverage_le_of_pointwise (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (S : ReducedTopology) (η b : ℝ) (hb : 0≤b)
    (h : ∀ Q, regularShapeDomain S (L+1) η Q → physicalScheduledEnergy M N L u S Q≤b) :
    physicalShapeAverage M N L u S η≤b :=
  DepthAverage.average_le_const _ _ hb h

lemma FullShapeControl.scheduled {M : Family}
    {Ns : ℕ → ℕ} {us : ℕ → Spec L×ℕ → ℝ} (h : FullShapeControl M L Ns us) :
    ScheduledControl M L Ns us := by
  constructor
  · intro η hη t ht
    filter_upwards [h.singleton_regular hη ht] with n hn
    apply physicalShapeAverage_le_of_pointwise M (Ns n+1) L (us n) .leaf η _ (by positivity)
    intro Q hQ
    rw [physicalScheduledEnergy_leaf]
    exact hn (Q none) (by
      simp only [regularSingletonDepths,Finset.mem_filter,Finset.mem_univ,true_and]
      exact hQ.1.1 none)
  · intro α _ _ D S T a k hk q denom
    apply DepthAverage.tendsto_average_zero
    intro Q
    have hh := (h.matrix (S Q) (a Q) (k Q) (hk Q) (T Q) (q Q)).abs.div_const |denom Q|
    simpa only [abs_zero,zero_div] using hh

end

/- Adapted from PhysicalMarkerControl.lean. -/
section
variable {L k : ℕ}

noncomputable def physicalMarkerMatrixCovariance (m : Fin (L+1) → ℝ)
    (S : PrescribedTree (L+1)) (a : S.Leaf) (M : Family)
    (N : ℕ) (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) (q : Option (Fin k) → T.Leaf) : ℝ :=
  markerMatrixCovariance
    (fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N))
    (rootAlphabet (Ω := M.Ω L N) (A := fun i : Labels L (Site N) => Alphabet i.1.1)) S a T q
    (rootTower (M.tower L N)
      (fun i => prior i.1.1) m (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u))
    (Fin.cons 0 m)
    (rootVector (readVector (M.read L N)))

lemma physicalShape_marker (hk : 0 < k) (m : Fin (L+1) → ℝ)
    (hm : ∀ j, 0 < m j) (hmono : Monotone m) (hend : m (Fin.last L) = 1)
    (S : PrescribedTree (L+1)) (a : S.Leaf) (M : Family)
    (N : ℕ) (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) (q : Option (Fin k) → T.Leaf) :
    physicalShapeCovariance m S a M N u (matrixSplitTest T q) false
      (spatialProduct (fun _ : S.Leaf => readVector
        (M.read L N))) =
      physicalMarkerMatrixCovariance m S a M N u T q := by
  have hh := shapeCovariance_marker S a
    (M.tower L N)
    (Fin.cons 0 m) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (M.read L N) T q
    (spatialProduct (fun _ : S.Leaf => readVector
      (M.read L N)))
    (measurable_base M L N) (fun j => (hm j).ne')
    (exponent_cons_monotone m (fun j => (hm j).le) hmono)
    (exponent_cons_nonneg m (fun j => (hm j).le)) (by simp) hend
    (by norm_num : (0:ℝ)≤1) (fun x => spatialProduct_bound _ (fun _ y i => readVector_bound _ y i) x)
    (M.law L N) (M.labels L N) (markLaw (weights L) N)
    (M.rate L N) (scoreRate N) hk
  refine hh.trans ?_
  unfold physicalMarkerMatrixCovariance markerMatrixCovariance
  congr 1
  funext z x
  rw [treeOverlap_eq_spatialProduct]
  rfl

lemma FullShapeControl.marker {M : Family}
    {Ns : ℕ → ℕ} {us : ℕ → Spec L×ℕ → ℝ} (h : FullShapeControl M L Ns us)
    (S : PrescribedTree (L+1)) (a : S.Leaf) (k : ℕ) (hk : 0<k)
    (T : PrescribedTree (L+1)) (q : Option (Fin k) → T.Leaf) :
    Tendsto (fun n => physicalMarkerMatrixCovariance (gridExponents L) S a M
      (Ns n+1) (us n) T q) atTop (𝓝 0) := by
  let F := fun n => spatialProduct (fun _ : S.Leaf =>
    readVector (M.read L (Ns n+1)))
  have hF : ∀ n x, |F n x|≤1 := fun n x => spatialProduct_bound _
    (fun _ y i => readVector_bound _ y i) x
  have hs := h.shape S a F 1 (by norm_num) hF k (matrixSplitTest T q) false
  simpa only [F,physicalShape_marker hk (gridExponents L) (gridExponents_pos L)
    (gridExponents_mono L) (gridExponents_last L)] using hs

end

/- Adapted from PhysicalOverlapConcentration.lean. -/
section
noncomputable local instance physicalOverlapConcentrationDictionaryDecidableEq (type : Type) :
    DecidableEq type := Classical.decEq type
variable {L : ℕ}

noncomputable def physicalOverlapVariance (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (S : ReducedTopology) (q : S.Vertex → Fin (L+1)) : ℝ :=
  scheduledOverlapVariance
    (fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N))
    (rootAlphabet (Ω := M.Ω L N) (A := fun i : Labels L (Site N) => Alphabet i.1.1)) S (fun v => (q v).val)
    (rootTower (M.tower L N)
      (fun i => prior i.1.1) (gridExponents L) (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u))
    (rootVector (readVector (M.read L N)))

noncomputable def physicalMarkerDefect (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (S : ReducedTopology) (Q : Option S.Vertex → Fin (L+1)) : ℝ :=
  scheduledMarkerDefect
    (fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N))
    (rootAlphabet (Ω := M.Ω L N) (A := fun i : Labels L (Site N) => Alphabet i.1.1))
    (Q none).val S (fun v => (Q (some v)).val)
    (rootTower (M.tower L N)
      (fun i => prior i.1.1) (gridExponents L) (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u))
    (rootVector (readVector (M.read L N)))

lemma FullShapeControl.markerDefect {M : Family}
    {Ns : ℕ → ℕ} {us : ℕ → Spec L×ℕ → ℝ} (h : FullShapeControl M L Ns us)
    (S : ReducedTopology) (Q : Option S.Vertex → Fin (L+1)) :
    Tendsto (fun t => physicalMarkerDefect M (Ns t+1) L (us t) S Q) atTop (𝓝 0) := by
  let d := (Q none).val
  let n := L-d
  have e : L+1=n+1+d := by dsimp [n,d]; have := (Q none).isLt; omega
  let A := realize n (d+1) S (fun v => (Q (some v)).val)
  let S' := stem (unary A) d
  let T' := stem (markerFork A) d
  let a := firstLeaf S'
  let q := markerColorTarget A d
  let m : Fin (n+1+d+1) → ℝ := fun j =>
    (Fin.cons 0 (gridExponents L) : Fin (L+2) → ℝ) (Fin.cast (congrArg (fun a => a+1) e.symm) j)
  let κ := partialKappa T' m (Finset.univ.image q)
  have hm : StrictMono m := by
    intro i j hij
    dsimp [m]
    rw [gridExponents_cons]
    apply (grid_strictMono (by omega : 0<L+1))
    simpa only [Fin.cast_lt_cast] using hij
  have hp : ∀ j, 0 ≤ m j := by
    intro j
    dsimp [m]
    rw [gridExponents_cons]
    exact grid_nonneg _
  have hend : m (Fin.last (n+1+d))=1 := by
    dsimp [m]
    simp only [Fin.cast_last]
    rw [gridExponents_cons]
    exact grid_last (by omega)
  have hκ : κ≠0 := partialKappa_ne_zero T' m hm hp _
  have hcard : 0<Fintype.card A.Leaf := by
    have : Nonempty A.Leaf := ⟨firstLeaf A⟩
    exact Fintype.card_pos
  have ht := h.marker (heightCast e.symm S') (leafHeightCast e.symm S' a)
    (Fintype.card A.Leaf) hcard (heightCast e.symm T') (fun c => leafHeightCast e.symm T' (q c))
  have heq (t : ℕ) : physicalMarkerMatrixCovariance (gridExponents L)
      (heightCast e.symm S') (leafHeightCast e.symm S' a) M (Ns t+1) (us t)
      (heightCast e.symm T') (fun c => leafHeightCast e.symm T' (q c)) =
      κ * physicalMarkerDefect M (Ns t+1) L (us t) S Q := by
    unfold physicalMarkerMatrixCovariance physicalMarkerDefect
    exact scheduledMarkerDefect_covariance _ _ n d S _ e _ (Fin.cons 0 (gridExponents L))
      (by rw [gridExponents_cons]; exact grid_strictMono (by omega))
      (by rw [gridExponents_cons]; exact grid_nonneg)
      (by rw [gridExponents_cons]; exact grid_last (by omega)) _
  have hx : Tendsto (fun t => κ*physicalMarkerDefect M (Ns t+1) L (us t) S Q) atTop (𝓝 0) := by
    simpa only [heq] using ht
  have hh := hx.div_const κ
  simpa only [mul_div_cancel_left₀ _ hκ,zero_div] using hh

lemma physicalOverlapVariance_le_marker (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (S : ReducedTopology) (Q : Option S.Vertex → Fin (L+1))
    (hq : ∀ v, (Q none).val+1≤(Q (some v)).val) :
    physicalOverlapVariance M N L u S (fun v => Q (some v)) ≤
      Real.sqrt (physicalScheduledEnergy M N L u S Q)+|physicalMarkerDefect M N L u S Q| := by
  unfold physicalOverlapVariance physicalScheduledEnergy physicalMarkerDefect
  exact root_scheduled_variance_le_marker _ _ _ _ _ _ (measurable_base M L N) _
    (fun y i => readVector_bound _ y i) (L-(Q none).val) (Q none).val S _
    (by have := (Q none).isLt; omega) hq

end

/- Adapted from PhysicalOverlapAverage.lean. -/
section
noncomputable local instance physicalOverlapAverageDecidableEq (carrier : Type) :
    DecidableEq carrier := Classical.decEq carrier
variable {L : ℕ}

lemma physicalOverlapVariance_nonneg (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (S : ReducedTopology) (q : S.Vertex → Fin (L+1)) :
    0≤physicalOverlapVariance M N L u S q := by
  unfold physicalOverlapVariance scheduledOverlapVariance
  exact root_overlapVariance_nonneg _ _ _ _ _ _ _ (measurable_base M L N) _
    (fun y i => readVector_bound _ y i)

lemma physicalOverlapVariance_le_one (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (S : ReducedTopology) (q : S.Vertex → Fin (L+1)) :
    physicalOverlapVariance M N L u S q≤1 := by
  unfold physicalOverlapVariance scheduledOverlapVariance
  exact root_overlapVariance_le_one _ _ _ _ _ _ _ (measurable_base M L N) _
    (fun y i => readVector_bound _ y i)

noncomputable def physicalOverlapAverage (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (S : ReducedTopology) (η : ℝ) : ℝ :=
  DepthAverage.average (regularOverlapDomain S (L+1) η) (physicalOverlapVariance M N L u S)

lemma physicalOverlapAverage_nonneg (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (S : ReducedTopology) (η : ℝ) :
    0≤physicalOverlapAverage M N L u S η :=
  DepthAverage.average_nonneg _ _ (physicalOverlapVariance_nonneg M N L u S)

lemma physicalOverlapAverage_le_one (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (S : ReducedTopology) (η : ℝ) :
    physicalOverlapAverage M N L u S η≤1 :=
  DepthAverage.average_le_const _ _ (by norm_num) (fun q _ => physicalOverlapVariance_le_one M N L u S q)

lemma physicalOverlapAverage_le_marker (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (S : ReducedTopology) {η : ℝ}
    (hη : 0<η) (hη1 : η≤1) (hlarge : 8<η*(L+1:ℕ)) :
    (η/8)*physicalOverlapAverage M N L u S η≤
      Real.sqrt (physicalShapeAverage M N L u S (η/8))+
      DepthAverage.average (regularShapeDomain S (L+1) (η/8))
        (fun Q => |physicalMarkerDefect M N L u S Q|) := by
  apply regular_overlap_average_bound S hη hη1 hlarge
    (physicalOverlapVariance M N L u S) (physicalScheduledEnergy M N L u S)
    (fun Q => |physicalMarkerDefect M N L u S Q|)
    (physicalOverlapVariance_nonneg M N L u S)
    (physicalScheduledEnergy_nonneg M N L u S) (fun _ => abs_nonneg _) ?_
  intro Q hQ
  apply physicalOverlapVariance_le_marker
  intro v
  exact admissible_lower S _ hQ.2 v

end

/- Adapted from PhysicalOverlapLimit.lean. -/
section
noncomputable local instance physicalOverlapLimitDecidableEq (carrier : Type) :
    DecidableEq carrier := Classical.decEq carrier
variable {L : ℕ}

noncomputable def physicalOverlapLimsup (M : Family) (L : ℕ)
    (Ns : ℕ → ℕ) (us : ℕ → Spec L×ℕ → ℝ) (S : ReducedTopology) (η : ℝ) : ℝ :=
  limsup (fun n => physicalOverlapAverage M (Ns n+1) L (us n) S η) atTop

lemma physicalOverlapLimsup_nonneg (M : Family) (L : ℕ)
    (Ns : ℕ → ℕ) (us : ℕ → Spec L×ℕ → ℝ) (S : ReducedTopology) (η : ℝ) :
    0≤physicalOverlapLimsup M L Ns us S η :=
  unit_limsup_nonneg (fun n => physicalOverlapAverage_nonneg M (Ns n+1) L (us n) S η)
    (fun n => physicalOverlapAverage_le_one M (Ns n+1) L (us n) S η)

lemma physicalOverlapLimsup_bound {M : Family}
    {Ns : ℕ → ℕ} {us : ℕ → Spec L×ℕ → ℝ} (h : FullShapeControl M L Ns us)
    (S : ReducedTopology) {η : ℝ} (hη : 0<η) (hη1 : η≤1) (hlarge : 8<η*(L+1:ℕ)) :
    (η/8)*physicalOverlapLimsup M L Ns us S η≤
      Real.sqrt (physicalShapeLimsup M L Ns us S (η/8)) := by
  have he : Tendsto (fun n => DepthAverage.average (regularShapeDomain S (L+1) (η/8))
      (fun Q => |physicalMarkerDefect M (Ns n+1) L (us n) S Q|)) atTop (𝓝 0) := by
    apply DepthAverage.tendsto_average_zero
    intro Q
    simpa only [abs_zero] using (h.markerDefect S Q).abs
  apply limsup_sqrt_error_bound _ _ _ (by positivity)
    (fun n => physicalOverlapAverage_nonneg M (Ns n+1) L (us n) S η)
    (fun n => physicalShapeAverage_le_one M (Ns n+1) L (us n) S (η/8)) he
  intro n
  exact physicalOverlapAverage_le_marker M (Ns n+1) L (us n) S hη hη1 hlarge

lemma physicalOverlapLimsup_antitone (M : Family) (L : ℕ)
    (Ns : ℕ → ℕ) (us : ℕ → Spec L×ℕ → ℝ) (S : ReducedTopology) :
    Antitone (physicalOverlapLimsup M L Ns us S) := by
  intro η ε hηε
  have hab (n : ℕ) : physicalOverlapAverage M (Ns n+1) L (us n) S ε≤
      physicalOverlapAverage M (Ns n+1) L (us n) S η := by
    apply DepthAverage.average_domain_bound
    · intro q hq
      refine ⟨⟨?_,?_⟩,hq.2⟩
      · intro v
        have hv := hq.1.1 v
        constructor <;> linarith
      · intro v w hvw
        exact hηε.trans_lt (hq.1.2 v w hvw)
    · intro q _; rfl
    · exact physicalOverlapVariance_nonneg M (Ns n+1) L (us n) S
  exact limsup_le_limsup (Eventually.of_forall hab)
    (IsCoboundedUnder.of_frequently_ge
      ((Eventually.of_forall (fun n => physicalOverlapAverage_nonneg M (Ns n+1) L (us n) S ε)).frequently))
    (isBoundedUnder_of_eventually_le
      (Eventually.of_forall (fun n => physicalOverlapAverage_le_one M (Ns n+1) L (us n) S η)))

theorem physicalOverlapLimsup_tendsto (M : Family)
    (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Spec L×ℕ → ℝ)
    (hcontrol : ∀ L, FullShapeControl M L (Ns L) (us L))
    (S : ReducedTopology) {η : ℝ} (hη : 0<η) :
    Tendsto (fun L => physicalOverlapLimsup M L (Ns L) (us L) S η) atTop (𝓝 0) := by
  let ε := min η 1
  have hε : 0<ε := lt_min hη (by norm_num)
  have hε1 : ε≤1 := min_le_right _ _
  have hs := (physicalShapeLimsup_tendsto M Ns us (fun L => (hcontrol L).scheduled)
    S (by positivity : 0<ε/8)).sqrt.div_const (ε/8)
  have hs' : Tendsto (fun L => Real.sqrt (physicalShapeLimsup M L (Ns L) (us L) S (ε/8))/(ε/8))
      atTop (𝓝 0) := by simpa using hs
  apply squeeze_zero' (Eventually.of_forall (fun L => physicalOverlapLimsup_nonneg M L (Ns L) (us L) S η)) _ hs'
  filter_upwards [eventually_large_overlap_grid hε] with L hL
  apply (physicalOverlapLimsup_antitone M L (Ns L) (us L) S (min_le_left _ _)).trans
  apply (le_div_iff₀ (by positivity : 0<ε/8)).mpr
  rw [mul_comm]
  exact physicalOverlapLimsup_bound (hcontrol L) S hε hε1 hL

end

/- Adapted from PhysicalSubtreeConcentration.lean. -/
section
noncomputable local instance physicalSubtreeConcentrationDecidableEq (type : Type) :
    DecidableEq type := Classical.decEq type
variable {L : ℕ}

noncomputable def physicalTreeVariance (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) : ℝ :=
  overlapVariance
    (fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N))
    (rootAlphabet (Ω := M.Ω L N) (A := fun i : Labels L (Site N) => Alphabet i.1.1)) T
    (rootTower (M.tower L N)
      (fun i => prior i.1.1) (gridExponents L) (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u))
    (rootVector (readVector (M.read L N)))

lemma physicalTreeVariance_nonneg (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) :
    0≤physicalTreeVariance M N L u T := by
  unfold physicalTreeVariance
  exact root_overlapVariance_nonneg _ _ _ _ _ _ _ (measurable_base M L N) _
    (fun y i => readVector_bound _ y i)

lemma physicalTreeVariance_le_one (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) :
    physicalTreeVariance M N L u T≤1 := by
  unfold physicalTreeVariance
  exact root_overlapVariance_le_one _ _ _ _ _ _ _ (measurable_base M L N) _
    (fun y i => readVector_bound _ y i)

theorem physicalSubtree_limsup_tendsto (M : Family)
    (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Spec L×ℕ → ℝ)
    (hcontrol : ∀ L, FullShapeControl M L (Ns L) (us L)) (K k : ℕ) :
    Tendsto (fun L => limsup (fun n => qExpect (grid (L+1) 0 (L+1))
      (subtreePotential K (physicalTreeVariance M (Ns L n+1) L (us L n)))
      k (single (L+1))) atTop) atTop (𝓝 0) := by
  apply qSubtree_limsup_tendsto K k
    (fun L n => physicalTreeVariance M (Ns L n+1) L (us L n))
    (fun L n => physicalTreeVariance_nonneg _ _ _ _)
    (fun L n => physicalTreeVariance_le_one _ _ _ _)
  intro S η hη
  exact physicalOverlapLimsup_tendsto M Ns us hcontrol S hη

end

/- Adapted from PhysicalShapeError.lean. -/
section
noncomputable local instance physicalShapeErrorDecidableEq (type : Type) :
    DecidableEq type := Classical.decEq type
variable {L : ℕ}

noncomputable def physicalTreeDeviation (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) : ℝ :=
  overlapDeviation
    (fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N))
    (rootAlphabet (Ω := M.Ω L N) (A := fun i : Labels L (Site N) => Alphabet i.1.1)) T
    (rootTower (M.tower L N)
      (fun i => prior i.1.1) (gridExponents L) (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u))
    (rootVector (readVector (M.read L N)))

lemma physicalTreeDeviation_le_variance (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) {t : ℝ} (ht : 0<t) :
    physicalTreeDeviation M N L u T ≤ physicalTreeVariance M N L u T/(2*t)+t/2 := by
  unfold physicalTreeDeviation physicalTreeVariance
  exact root_overlapDeviation_le_variance _ _ _ _ _ _ _ (measurable_base M L N) _
    (fun y i => readVector_bound _ y i) ht

noncomputable def physicalShapeDeviation (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) : ℝ :=
  shapeDeviation
    (fullRootLaw (M.law L N) (M.labels L N)
      (markLaw (weights L) N) (M.rate L N) (scoreRate N))
    (rootAlphabet (Ω := M.Ω L N) (A := fun i : Labels L (Site N) => Alphabet i.1.1)) T
    (rootTower (M.tower L N)
      (fun i => prior i.1.1) (gridExponents L) (base M L N)
      (dictionaryFactor (probe M direction N) (probe M anchor N) u))
    (rootVector (readVector (M.read L N)))

lemma physicalShapeDeviation_nonneg (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (T : PrescribedTree (L+1)) :
    0 ≤ physicalShapeDeviation M N L u T := shapeDeviation_nonneg _ _ _ _ _

lemma physicalShapeDeviation_qExpect_le (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) {t : ℝ} (ht : 0<t) (k : ℕ) :
    qExpect (grid (L+1) 0 (L+1)) (physicalShapeDeviation M N L u) k (single (L+1)) ≤
      (2:ℝ)^(k+1)*(qExpect (grid (L+1) 0 (L+1))
        (subtreePotential (k+1) (physicalTreeVariance M N L u)) k (single (L+1))/(2*t)+t/2) := by
  apply qExpect_shapeDeviation_le _ _ _ _ _ (physicalTreeVariance_nonneg M N L u) ht
  exact fun T => physicalTreeDeviation_le_variance M N L u T ht

theorem physicalShapeError_tendsto (M : Family)
    (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Spec L×ℕ → ℝ)
    (hcontrol : ∀ L, FullShapeControl M L (Ns L) (us L)) (k : ℕ) :
    Tendsto (fun L => limsup (fun n => qExpect (grid (L+1) 0 (L+1))
      (physicalShapeDeviation M (Ns L n+1) L (us L n)) k (single (L+1))) atTop)
      atTop (𝓝 0) := by
  apply doubleLimit_young _ (fun L n => qExpect (grid (L+1) 0 (L+1))
    (subtreePotential (k+1) (physicalTreeVariance M (Ns L n+1) L (us L n)))
    k (single (L+1))) ((2:ℝ)^(k+1)) (by positivity)
  · intro L n
    exact qExpect_nonneg _ (grid_strictMono (by omega)).monotone grid_nonneg
      _ (physicalShapeDeviation_nonneg _ _ _ _) _ _
  · intro L
    exact qExpect_subtree_bounded (k+1) k _ (fun _ _ => physicalTreeVariance_le_one _ _ _ _ _)
  · intro t ht L n
    exact physicalShapeDeviation_qExpect_le _ _ _ _ ht k
  · exact physicalSubtree_limsup_tendsto M Ns us hcontrol (k+1) k

end

/-- From single-type score deviations to all finite polarized identities. -/
theorem full_control (M : Family) (L : ℕ) (Ns : ℕ → ℕ) (us : ℕ → Spec L×ℕ → ℝ)
    (he : ∀ j, Tendsto (fun n => deviation (weights L) prior (gridExponents L) direction anchor
      M j (Ns n+1) (us n)) atTop (𝓝 0)) :
    FullShapeControl M L Ns us := by
  let m := gridExponents L
  have hm := gridExponents_pos L
  have hmono := gridExponents_mono L
  have hend := gridExponents_last L
  have hcoef (S : PrescribedTree (L+1)) (a : S.Leaf)
      (f : (n : ℕ) → (S.Leaf → FinitePath (M.Ω L (Ns n+1)) (L+1)) → ℝ)
      (B : ℝ) (hB : 0 ≤ B) (hf : ∀ n x, |f n x| ≤ B) (q : Spec L) (k : ℕ) :=
    physical_coefficients_tendsto (weights L) prior m direction anchor S a M Ns us f
      hm hmono hend hB hf direction_bound anchor_bound weights_pos he q k
  constructor
  /- Adapted from CompleteShapeSelection.lean. -/
  intro S a f B hB hf k F spinAnchor
  by_cases hk : k = 0
  · subst k
    simp_rw [physicalShape_zero (gridExponents L) (fun j => hm j) hmono hend S a M _ _
      F spinAnchor _ hB (hf _)]
    simpa using (hcoef S a f B hB hf (zeroSpec L spinAnchor) 0).const_mul (F (fun _ _ => L+1))
  have hk' : 0 < k := Nat.pos_of_ne_zero hk
  simp_rw [physicalShape_expansion hk' (gridExponents L) (fun j => hm j) hmono hend
    S a M _ _ F spinAnchor _ hB (hf _)]
  have hh (r : ℕ) (b c : Fin r → Option (Fin k)) (d : Fin r → Fin L) :
      Tendsto (fun n => physicalHistoryCovariance (gridExponents L) S a M (Ns n+1) (us n)
        b c d spinAnchor (f n)) atTop (𝓝 0) := by
    simp_rw [physicalHistory_polarization hk' (gridExponents L) (fun j => hm j) hmono hend
      S a M _ _ b c d spinAnchor _ hB (hf _)]
    have ht := tendsto_finsetSum (Finset.univ : Finset (Fin k → Bool))
      (fun e _ => (hcoef S a f B hB hf (polarizedSpec hk' e b c d spinAnchor) k).const_mul
        (∏ j, Polarization.sign (e j)))
    simpa using ht.const_mul ((k:ℝ)^k / 2^k)
  have ht := tendsto_finsetSum (Finset.univ : Finset (Finset (SharingIndex L (Option (Fin k)))))
    (fun s _ => (hh _ (fun j => (requirementMap s j).1) (fun j => (requirementMap s j).2.1)
        (fun j => (requirementMap s j).2.2)).const_mul
      (BooleanPolynomial.coefficient (fun y => F (splitFromProfile y)) s))
  simpa using ht

/-- Simultaneous convergence on the prescribed growth law, summed over all
nonempty subsets of k+1 leaves. The background may vary arbitrarily with L,N. -/
theorem prescribed_trees (M : Family)
    (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Spec L×ℕ → ℝ)
    (he : ∀ L j, Tendsto (fun n => deviation (weights L) prior (gridExponents L) direction anchor
      M j (Ns L n+1) (us L n)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun L => limsup (fun n => qExpect (grid (L+1) 0 (L+1))
      (physicalShapeDeviation M (Ns L n+1) L (us L n)) k (single (L+1))) atTop)
      atTop (𝓝 0) :=
  physicalShapeError_tendsto M Ns us (fun L => full_control M L (Ns L) (us L) (he L)) k

#print axioms prescribed_trees

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
