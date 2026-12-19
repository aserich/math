-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Secant

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


variable {p : ℕ}

def inserted (M : Family) (L N : ℕ) (u : Kind L → ℝ) (F : Table κ p) : ℝ :=
  coinMean fun e => insertionLog M N L u (p+1) (F e)

/-- A single fresh unary factor suffices. The last p auxiliary labels
are deterministic finite hierarchies. The trial q is completely arbitrary. -/
def AllowsMove (M : Family) (L N : ℕ) (u : Kind L → ℝ) (F : Table κ p) (ε : ℝ) : Prop :=
  ∀ q : Hierarchy (L+1), ∃ v,
    inserted M L N u F - edge F q <
      (p+1:ℝ)*(field F (trial M N L u) v - field F q v) + ε

theorem near_direction (M : Family) (hV : Supported M)
    (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Kind L → ℝ)
    (hs : ∀ L, Tendsto (Ns L) atTop atTop) (h : NearSequence M Ns us)
    (F : ℕ → ℕ → Table κ p) {B ε : ℝ} (hb : 0 ≤ B)
    (hf : ∀ L n e s, |F L n e s| ≤ B) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ n in atTop, AllowsMove M L (Ns L n+1) (us L n) (F L n) ε := by
  let δ := ε/2
  have hd : 0 < δ := by unfold δ; positivity
  let d := fun e L n =>
    insertionLog M (Ns L n+1) L (us L n) (p+1) (F L n e) -
    trialLog L (trial M (Ns L n+1) L (us L n)) (gridM L) (FiniteLaw.spinLog (F L n e))
  have hg (e : κ) : ∀ᶠ L in atTop, ∀ᶠ n in atTop, d e L n < δ := by
    have hu := reservoir_insertion M hV Ns us hs h (p+1) (fun L n => F L n e)
      hb (fun L n => hf L n e)
    filter_upwards [hu.eventually (gt_mem_nhds hd)] with L hL
    have hz : limsup (fun n => |d e L n|) atTop < δ := hL
    have hh : IsBoundedUnder (·≤·) atTop (fun n => |d e L n|) := by
      refine isBoundedUnder_of_eventually_le (a := B+B) (Eventually.of_forall fun n => ?_)
      exact (abs_sub _ _).trans (add_le_add
        (insertionLog_bound _ _ _ _ _ _ (hf L n e)) (trialLog_bound _ _ _ _ _ _ (hf L n e)))
    filter_upwards [eventually_lt_of_limsup_lt hz hh] with n hn
    exact (le_abs_self _).trans_lt hn
  filter_upwards [eventually_all.mpr hg] with L hf'
  filter_upwards [eventually_all.mpr hf'] with n hn
  intro q
  obtain ⟨v,hv⟩ := best_direction _ (hf L n) (trial M (Ns L n+1) L (us L n)) q hd
  refine ⟨v,?_⟩
  have heq : inserted M L (Ns L n+1) (us L n) (F L n) -
      edge (F L n) (trial M (Ns L n+1) L (us L n)) =
      coinMean (fun e => d e L n) := by
    unfold inserted edge d coinMean
    rw [FiniteLaw.expect_sub]
  have hbound : coinMean (fun e => d e L n) ≤ δ :=
    (FiniteLaw.uniform.expect_mono (fun e => (hn e).le)).trans_eq (FiniteLaw.uniform.expect_const _)
  have h2 : δ+δ=ε := by unfold δ; ring
  linarith

#print axioms near_direction

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible

