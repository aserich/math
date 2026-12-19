module

public import Capacity.Design

/-! The two output entropies in the ordinary MAC cut formula. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace MAC
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i,Fintype (X i)]
    (W : Ch (Input X)) (p : Product X) (S : Finset ι)

/-- Entropy of the physical output conditional on the inputs outside S. -/
def givenOther :=
  ((FD.pi p).map (other S)).E fun r ↦
    (((FD.pi p).fibre (other S) r).bind W.law).ent

/-- Entropy of the physical output conditional on all the inputs. -/
def givenAll := (FD.pi p).E fun x ↦ (W.law x).ent

theorem cut_entropy : cut W p S = givenOther W p S - givenAll W p := by
  rw [cut,Ch.gain_post]
  change ((FD.pi p).map (other S)).E (fun r ↦
    (((FD.pi p).fibre (other S) r).bind W.law).ent -
    ((FD.pi p).fibre (other S) r).E fun x ↦ (W.law x).ent) = _
  rw [FD.sub,FD.fibre_E]
  rfl

theorem Design.rate_entropy (D : Design X) :
    D.rate W S = D.law.E (fun j ↦ givenOther W (D.use j) S) -
      D.law.E (fun j ↦ givenAll W (D.use j)) := by
  simp only [rate,cut_entropy,FD.sub]

end MAC
end
end Capacity

