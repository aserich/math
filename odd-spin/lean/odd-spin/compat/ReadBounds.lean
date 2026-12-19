-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ReadCost

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p L N : ℕ} [NeZero N] {B : ℝ} {F : Table κ p}

def context (d : ℝ≥0) (F : Table κ p) (N : ℕ) (u : Kind L → ℝ) :=
  experiment F (reservoirRate d p) N u

lemma exchange (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (hs : Symmetric F)
    (u : Kind L → ℝ) (d : ℝ≥0) (j : Fin (p+1)) :
    Exchange d F j (context d F N u) (exchangeError B d p N) := by
  intro v
  have hn : Limited (Cavity.fresh F j v) B := fun _ => changed_fits hf j v
  have ho : Limited (veteran F j v) B := fun _ => old_fits hf j v
  rw [context,result_weighted hn,result_weighted ho]
  exact exchange_bound hb hf hs u d j v

theorem increment (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (hs : Symmetric F)
    (u : Kind L → ℝ) (d : ℝ≥0) (j : Fin (p+1)) :
    |(pressure (graphFamily d F) L (N+1) u - pressure (graphFamily d F) L N u) -
      (addSpin d F j (context d F N u) - addEdges d F (context d F N u))| ≤
        jointError B d p N := by
  have hn : Limited (Cavity.plain F L j) B := fun _ => raw_fits hb hf j
  have ho : Limited (batch F L) B := fun _ e _ => extra_fits hb hf e
  rw [addSpin,addEdges,context,result_weighted hn,result_weighted ho,total_eq,total_eq]
  exact step_bound hb hf hs u d j

#print axioms increment
#print axioms exchange

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
