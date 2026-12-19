-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ContactFee
public import ContactPressure
public import ContactInsertion

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false


/-!
The maximum exists. Every maximizer controls all prescribed trees and
all uniformly bounded finite insertions in the indicated ordered limits.
-/

def Maximizes (M : Family) (L N : ℕ) (u : Kind L → ℝ) : Prop :=
  u ∈ Box L ∧ IsMaxOn (fun v => pressure M L N v - penalty L N v) (Box L) u

theorem exists_maximum (M : Family) (L N : ℕ) {C : ℝ} (hc : Controlled M L N C) :
    ∃ u, Maximizes M L N u :=
  (box_compact L).exists_isMaxOn (box_nonempty L)
    ((pressure_continuous M L N hc).continuousOn.sub (continuousOn_penalty L N))

theorem contact_coordinate (M : Family) (L N : ℕ) {C : ℝ} (hN : 1 ≤ N)
    (hc : Controlled M L N C) {u : Kind L → ℝ} (hu : Maximizes M L N u) (j : Kind L) :
    Coordinate M L N u j (deviationConstant C) := by
  have hf := fluctuation M L N u j hN hc
  refine ⟨hu.1 j,fun v hv => (hf v hv).1,fun v hv => (hf v hv).2,
    fun v hv => pressure_slope M L N u j (hu.1 j) hv (hf _ (hu.1 j)).1 (hf v hv).1,?_⟩
  intro v hv
  have hx : X M L N u j (u j) = sample M L N u := by
    rw [← sample_update M L N u j (hu.1 j),Function.update_eq_self]
  rw [hx,← sample_update M L N u j hv]
  change pressure M L N (Function.update u j v) - _ ≤ pressure M L N u - _
  have hf' := penalty_update L N hu.1 j hv
  unfold feeTerm at hf'
  have ht := hu.2 (box_update hu.1 j hv)
  change pressure M L N (Function.update u j v) - penalty L N (Function.update u j v) ≤
     pressure M L N u - penalty L N u at ht
  linarith

/-- Uniform at each fixed grid. The size of the bound can depend on L. -/
def SequenceOfMaxima (M : Family) (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Kind L → ℝ) : Prop :=
  ∀ L, ∃ C : ℝ, ∀ᶠ n in atTop,
    Controlled M L (Ns L n+1) C ∧ Maximizes M L (Ns L n+1) (us L n)

theorem SequenceOfMaxima.estimates {M : Family} {Ns : ℕ → ℕ → ℕ}
    {us : (L : ℕ) → ℕ → Kind L → ℝ} (h : SequenceOfMaxima M Ns us) :
    ∀ L j, ∃ K : ℝ, ∀ᶠ n in atTop, Coordinate M L (Ns L n+1) (us L n) j K := by
  intro L j
  obtain ⟨C,hC⟩ := h L
  refine ⟨deviationConstant C,?_⟩
  filter_upwards [hC] with n hn
  exact contact_coordinate _ _ _ (by omega) hn.1 hn.2 j


theorem all_trees (M : Family)
    (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Kind L → ℝ)
    (hs : ∀ L, Tendsto (Ns L) atTop atTop) (h : SequenceOfMaxima M Ns us) (k : ℕ) :
    Tendsto (fun L => limsup (fun n => qExpect (grid (L+1) 0 (L+1))
      (physicalShapeDeviation M (Ns L n+1) L (us L n)) k (single (L+1))) atTop)
      atTop (𝓝 0) :=
  trees_at_maxima M Ns us hs h.estimates k

/-- At fixed arity, every insertion of bounded absolute log weight can be compared
with the independent trial. The trial is read directly from the maximizing model. -/
theorem insertion_at_penalized_maxima (M : Family) (hV : Supported M)
    (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Kind L → ℝ)
    (hs : ∀ L, Tendsto (Ns L) atTop atTop) (h : SequenceOfMaxima M Ns us)
    (a : ℕ) (F : ℕ → ℕ → (Fin a → Spin) → ℝ) {D : ℝ} (hD : 0≤D) (hF : ∀ L n s, |F L n s|≤D) :
    Tendsto (fun L => limsup (fun n =>
      |insertionLog M (Ns L n+1) L (us L n) a (F L n)-
        trialLog L (trial M (Ns L n+1) L (us L n))
          (fun i => gridExponents L i.castSucc) (FiniteLaw.spinLog (F L n))|) atTop)
      atTop (𝓝 0) :=
  insertionLog_comparison_tendsto M hV Ns hs us h.estimates a F hD hF

#print axioms exists_maximum
#print axioms all_trees
#print axioms insertion_at_penalized_maxima

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
