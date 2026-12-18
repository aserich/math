module
public import UE.Instance
public import UE.Backbone

@[expose] public section
namespace UE.Fibre
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype M] {k m K : ℕ}
  {W : Rules A M k} {X : Sample V M m k}

/-- Changing the root symbol bijectively, with a common bounded support. -/
def Flexible (W : Rules A M k) (X : Sample V M m k) (i : V) (K : ℕ) :=
  ∃ T : Finset V, T.card ≤ K ∧ ∀ a b : A,
    ∃ e : {z : V → A // solves W X z ∧ z i = a} ≃ {z : V → A // solves W X z ∧ z i = b},
      ∀ z j, j ∉ T → (e z).val j = z.val j

end
end UE.Fibre
