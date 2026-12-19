-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
/-
Adapted from OpenAI, Family 221, revision d8a83e95f2784780115951f4e26343f0de305676,
OAI.Probability.DilutedSpin.PhysicalInsertionComparison, PhysicalInsertionLimit
and TerminalInterior. Apache License 2.0, see LICENSE.
Changes December 2026: arbitrary finite prior towers and readout functions,
the penalized maximizing sequence, and uniformly bounded size-dependent tests.
-/
public import ContactTrees
public import OAI.Probability.DilutedSpin.PhysicalInsertionLimit

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

section
variable {Ω I : Type} [Fintype Ω] {A : I → Type} [∀ i, Fintype (A i)]

/-- At each sequence of nonterminal outcomes the last kernel puts
positive mass on each of the two spin values. -/
def Both : (r : ℕ) → KernelTower Ω (r+1) → (FinitePath Ω (r+1) → Spin) → Prop
  | 0,T,V => (∃ x, 0<T.1.weight x ∧ spin (V (x,())) < 1) ∧
              (∃ x, 0<T.1.weight x ∧ -1 < spin (V (x,())))
  | r+1,T,V => ∀ x, Both r (T.2 x) (fun y => V (x,y))

lemma both_tilt (r : ℕ) {k : ℕ} (roots : Fin k → I)
    (T : KernelTower Ω (r+1)) (Q : (i : I) → Fin (r+1) → FiniteLaw (A i))
    (m : Fin (r+1) → ℝ) (f : FinitePath (Ω×Row roots) (r+1) → ℝ)
    (V : FinitePath Ω (r+1) → Spin) (hV : Both r T V) :
    TerminalInterior r (tilt (r+1) (tower roots (r+1) T Q) m f)
      (fun y => spin (V (physical roots (r+1) y))) := by
  induction r with
  | zero =>
    exact FiniteLaw.bind_tilt_spinMean_interior T.1 (FiniteLaw.pi (fun j => Q (roots j) 0))
      (m 0) (fun x => f (x,())) (fun x => spin (V (x,())))
      (fun _ => (abs_spin _).le) hV.1 hV.2
  | succ r ih =>
    intro x
    exact ih (T.2 x.1) (fun i j => Q i j.succ) (fun j => m j.succ)
      (fun y => f (x,y)) (fun y => V (x.1,y)) (hV x.1)
end

def Supported (M : Family) : Prop :=
  ∀ L N, 0 < N → ∀ i, Both L (M.tower L N) (M.read L N i)

def read (M : Family) (N L : ℕ) (y : FinitePath (M.Ω L N) (L+1)) (i : Site N) : Spin :=
  M.read L N i y


noncomputable def trial (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) : Hierarchy (L+1) :=
  rootEncodingLaw
    (M.tower L N)
    (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (fun y i => spin (read M N L y i)) (measurable_base M L N) (P M L N)

noncomputable def insertionLog (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (a : ℕ) (F : (Fin a → Spin) → ℝ) : ℝ :=
  ∫ z, sameInsertionAverage
    (M.tower L N)
    (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (read M N L) a F z ∂P M L N

lemma insertionLog_bound (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (a : ℕ) (F : (Fin a → Spin) → ℝ) {D : ℝ} (hF : ∀ s, |F s|≤D) :
    |insertionLog M N L u a F|≤D := by
  apply abs_integral_le_bound
  intro z
  exact sameInsertionAverage_bound _ _ _ _ _ _ (gridExponents_pos L) a F hF z

 
lemma insertionLog_comparison (M : Family) (hV0 : Supported M) (N L : ℕ) (hN : 0<N)
    (u : Spec L×ℕ → ℝ) (a : ℕ) (F : (Fin a → Spin) → ℝ) {D : ℝ}
    (hD : 0≤D) (hF : ∀ s, |F s|≤D) (K : ℕ) :
    |insertionLog M N L u a F-
      trialLog L (trial M N L u)
        (fun i => gridExponents L i.castSucc) (FiniteLaw.spinLog F)| ≤
      2*(∑' k : ℕ, |insertionRadius D|^(k+K+1)/(k+K+1))+
      ∑ k∈Finset.range K, |insertionRadius D|^(k+1)/(k+1)*((a:ℝ)*
        qExpect (grid (L+1) 0 (L+1)) (physicalShapeDeviation M N L u) k (single (L+1))) := by
  let T := M.tower L N
  let Q := fun i : Labels L (Site N) => prior i.1.1
  let weight := base M L N
  let old := dictionaryFactor (probe M direction N) (probe M anchor N) u
  have hV (z : Roots L N) (i : Site N) :
      TerminalInterior L (rootTower T Q (gridExponents L) weight old z)
        (fun y => rootVector (fun w j => spin (read M N L w j)) z y i) :=
    both_tilt L (rootArray z.2.2.1 z.2.2.2) T Q (gridExponents L) _
      (M.read L N i) (hV0 L N hN i)
  have htrial := integral_independentInsertion_trialLog (P M L N) T Q
    (gridExponents L) weight old (read M N L) (measurable_base M L N) a F
    (gridExponents_pos L) (gridExponents_last L) hV
  change |insertionLog M N L u a F - _|≤_
  rw [show trialLog L (trial M N L u)
      (fun i => gridExponents L i.castSucc) (FiniteLaw.spinLog F) = _ from htrial.symm]
  have hqpos (j : Fin (L+1)) : grid (L+1) 0 (L+1) j.succ≠0 := by
    have h := congr_fun (grid_succ_eq L) j
    rw [h]
    exact ne_of_gt (gridExponents_pos L j)
  have hv' : ∀ z i, TerminalInterior L (rootTower T Q
      (fun j => grid (L+1) 0 (L+1) j.succ) weight old z)
      (fun y => rootVector (fun w j => spin (read M N L w j)) z y i) := by
    rw [grid_succ_eq]
    exact hV
  have hh := integral_root_log_comparison (P M L N) T Q
    (grid (L+1) 0 (L+1)) weight old (read M N L) (measurable_base M L N)
    (grid_strictMono (by omega)).monotone grid_nonneg hqpos
    (by simp [grid]) (grid_last (by omega)) hv' a F hD hF K
  simp only [grid_succ_eq] at hh
  exact hh

lemma trialLog_bound (M : Family) (N L : ℕ)
    (u : Spec L×ℕ → ℝ) (a : ℕ) (F : (Fin a → Spin) → ℝ) {D : ℝ} (hF : ∀ s, |F s|≤D) :
    |trialLog L (trial M N L u)
      (fun i => gridExponents L i.castSucc) (FiniteLaw.spinLog F)|≤D := by
  exact (trialLog_continuous_bound L _ (FiniteLaw.spinLog_continuous F) (FiniteLaw.spinLog_bound F hF)
    _ (fun i => gridExponents_pos L i.castSucc)).2 _

/-- Every uniformly bounded finite insertion has vanishing comparison error in
 the manuscript's ordered limits, under the score criterion. -/
theorem insertionLog_of_errors (M : Family) (hV0 : Supported M)
    (Ns : ℕ → ℕ → ℕ)
    (us : (L : ℕ) → ℕ → Spec L×ℕ → ℝ)
    (h : ∀ L j, Tendsto (fun n => error M L (Ns L n+1) (us L n) j) atTop (𝓝 0))
    (a : ℕ) (F : ℕ → ℕ → (Fin a → Spin) → ℝ) {D : ℝ} (hD : 0≤D) (hF : ∀ L n s, |F L n s|≤D) :
    Tendsto (fun L => limsup (fun n =>
      |insertionLog M (Ns L n+1) L (us L n) a (F L n)-
        trialLog L (trial M (Ns L n+1) L (us L n))
          (fun i => gridExponents L i.castSucc) (FiniteLaw.spinLog (F L n))|) atTop) atTop (𝓝 0) := by
  let f := fun k L n => qExpect (grid (L+1) 0 (L+1))
    (physicalShapeDeviation M (Ns L n+1) L (us L n)) k (single (L+1))
  have hf (k L : ℕ) : IsBoundedUnder (·≤·) atTop (f k L) := by
    refine isBoundedUnder_of_eventually_le (a := (2:ℝ)^(k+1)*2) (Eventually.of_forall (fun n => ?_))
    apply qExpect_shape_bound _ (grid_strictMono (by omega)).monotone grid_nonneg
      (by simp [grid]) (grid_last (by omega))
    intro S
    exact @shapeDeviation_bound _ _ _ _ _ (P.prob M L (Ns L n+1)) _ _ S _ _ (fun z y i => readVector_bound _ _ _)
  apply series_double_limit _ f (fun k => |insertionRadius D|^(k+1)/(k+1)*(a:ℝ))
    (fun K => 2*(∑' k : ℕ, |insertionRadius D|^(k+K+1)/(k+K+1)))
  · intros; exact abs_nonneg _
  · intro L
    refine isBoundedUnder_of_eventually_le (a := 2*D) (Eventually.of_forall (fun n => ?_))
    have h1 := insertionLog_bound M (Ns L n+1) L (us L n) a (F L n) (hF L n)
    have h2 := trialLog_bound M (Ns L n+1) L (us L n) a (F L n) (hF L n)
    exact (abs_sub _ _).trans (by linarith)
  · intro k; positivity
  · exact hf
  · exact prescribed_trees M Ns us h
  · exact logSeries_tail_tendsto D
  · intro K L n
    simpa only [f,mul_assoc] using insertionLog_comparison M hV0 (Ns L n+1) L
      (by omega) (us L n) a (F L n) hD (hF L n) K

/-- Every uniformly bounded finite insertion has vanishing comparison error in
 the manuscript's ordered limits, at coordinatewise pressure maxima. -/
theorem insertionLog_comparison_tendsto (M : Family) (hV0 : Supported M)
    (Ns : ℕ → ℕ → ℕ) (hNs : ∀ L, Tendsto (Ns L) atTop atTop)
    (us : (L : ℕ) → ℕ → Spec L×ℕ → ℝ)
    (h : ∀ L j, ∃ K : ℝ, ∀ᶠ n in atTop, Coordinate M L (Ns L n+1) (us L n) j K)
    (a : ℕ) (F : ℕ → ℕ → (Fin a → Spin) → ℝ) {D : ℝ} (hD : 0≤D) (hF : ∀ L n s, |F L n s|≤D) :
    Tendsto (fun L => limsup (fun n =>
      |insertionLog M (Ns L n+1) L (us L n) a (F L n)-
        trialLog L (trial M (Ns L n+1) L (us L n))
          (fun i => gridExponents L i.castSucc) (FiniteLaw.spinLog (F L n))|) atTop) atTop (𝓝 0) :=
  insertionLog_of_errors M hV0 Ns us
    (fun L j => score_error_limit M L (Ns L) (us L) (hNs L) j (h L j)) a F hD hF

#print axioms insertionLog_comparison_tendsto

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
