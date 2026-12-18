module
public import Profiles.Comparison

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

variable {s : ℝ} [DecidableEq T]
variable {Z : Type} {L : Filter Z} {G H : Z → Experiment T Q b}
  {P : Population T Q b} {size : Z → ℝ} {hs : ∀ z, 0 < size z}
variable [Nonempty Q] [Fintype T]
variable {B : ℕ → Packet T Q b} {hb : ∀ n, (B n).active} {M : ℝ}

namespace Population

theorem limit (g : Approaches G hs L P) (h : Tendsto size L atTop)
    {w : T → Trial Q} (hw : P.optimum w) (q : Quantity) :
    Tendsto (fun z => (G z).cost q / size z) L (𝓝 (P.value q w)) := by
  obtain ⟨M,hM,he⟩ := P.slack
  choose B hb e x hx hv using P.rational
  have ht := grid_cost q hM h hs (fun n => hv n q) (P.selection_limit hx hw q)
  have hg : Approaches (fun y : ℕ × Z => G y.2) (fun y => hs y.2) (atTop.curry L) P :=
    ⟨second.mpr g.left,second.mpr g.right⟩
  exact second.mp ((converge_grid e hM h).transfer hg (enough g e hM he) ht)

end Population

end
end Profiles

