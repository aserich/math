-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PhysicalFamily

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

variable {p L N : ℕ}

abbrev Files (κ : Type) (p L N : ℕ) :=
  (Σ k : ℕ, Fin k → Counts.Bond κ N p) × Points L (max N 1)

def trace (p L N : ℕ) (z : Roots L N) : Files κ p L N :=
  (⟨z.2.1.1,labels _ z.2.1.2⟩,z.2.2)

lemma trace_meas (f : Files κ p L N → ℕ) : Measurable (fun z => f (trace p L N z)) := by
  let : MeasurableSpace (Counts.Bond κ N p) := ⊤
  let : MeasurableSingletonClass (Counts.Bond κ N p) := ⟨fun _ => trivial⟩
  let g := fun t : Sigma (RootPath ℝ) => (⟨t.1,labels _ t.2⟩ : Σ k : ℕ, Fin k → Counts.Bond κ N p)
  have hg (b : Points L (max N 1)) : Measurable (fun t => f (g t,b)) := by
    refine measurable_sigmaUncurry (f := fun k y => f (⟨k,labels _ y⟩,b)) ?_
    intro k
    have hh : Measurable (labels (β := Counts.Bond κ N p) k) :=
      Measurable.of_eval fun i => measurable_get.comp (measurable_rootArray k i)
    exact (measurable_of_countable (fun z : Fin k → Counts.Bond κ N p => f (⟨k,z⟩,b))).comp hh
  have ha : Measurable (fun z : Sigma (RootPath ℝ) × Points L (max N 1) => f (g z.1,z.2)) :=
    measurable_prodSigma (f := fun t l b => f (g t,⟨l,b⟩))
      (fun l => measurable_from_prod_countable_left (fun b => hg ⟨l,b⟩))
  exact ha.comp measurable_snd

def bulkNet (F : Table κ p) (u : Kind L → ℝ) (z : Roots L N) : Net L N :=
  (decorate u z.2.2).sampled (realized (clause F) z.2.1)

def rebuild (F : Table κ p) (u : Kind L → ℝ) (a : Files κ p L N) : Net L N :=
  (decorate u a.2).sampled (∑ i, clause F (a.1.2 i))

def experiment (F : Table κ p) (r : ℕ → ℝ≥0) (N : ℕ) (u : Kind L → ℝ) : Experiment L N where
  Z := Roots L N
  inhabited' := ⟨((rootArrayEquiv (X := ℝ) N).symm (fun _ => 0),⟨0,()⟩,⟨0,()⟩)⟩
  μ := P (make F r) L N
  net := bulkNet F u
  record z := (Countable.exists_injective_nat (Files κ p L N)).choose (trace p L N z)
  meas := trace_meas _
  same _ _ h := congrArg (rebuild F u) ((Countable.exists_injective_nat (Files κ p L N)).choose_spec h)

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
