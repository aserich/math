module
public import Bethe.PairRule

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}
variable {u : Tape} {w : Labels.Ω} {L : Law c W} {r : ℕ}


open OrderBall Direct

theorem port_erase (z : Hue) (hj : j ∈ a.near i) (hk : k ∈ (a.near i).erase j) :
    a.rank z i k ∈ (a.ports z i).erase (a.rank z i j) :=
  mem_erase.mpr ⟨fun e => (mem_erase.mp hk).1 (a.rank_inj z i (mem_erase.mp hk).2 hj e),
    port z (mem_erase.mp hk).2⟩

def offPort (z : Hue) (hj : j ∈ a.near i) :
    ↥((a.near i).erase j) ≃ ↥((a.ports z i).erase (a.rank z i j)) :=
  Equiv.ofBijective (fun k => ⟨_,port_erase z hj k.property⟩)
    ⟨fun k l h => Subtype.ext (a.rank_inj z i (mem_erase.mp k.property).2
      (mem_erase.mp l.property).2 (congrArg Subtype.val h)),by
      rintro ⟨k,hk⟩
      obtain ⟨hne,hh⟩ := mem_erase.mp hk
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hh
      exact ⟨⟨l,mem_erase.mpr ⟨fun e => hne (congrArg _ e),hl⟩⟩,rfl⟩⟩

theorem tag_match (h : Linked L a z i u w) (hj : j ∈ a.near i) :
    (a.w i j,u (key i j)) =
      (L.tree.seeds.w (a.seen z i,w) (a.rank z i j),
        L.tree.random.tag (a.seen z i,w) (a.rank z i j)) :=
  Prod.ext (weight_rank z hj).symm (h.read hj).symm

theorem forward_port (L : Law c W) (z : Hue) (w : Labels.Ω) (hj : j ∈ a.near i) :
    L.tree.seeds.move (a.seen z i,w) (a.rank z i j) =
      (a.seen z j,Address.shift (token L a z i j) w) :=
  Prod.ext (State.step_to z hj) rfl

theorem backward_port (L : Law c W) (z : Hue) (w : Labels.Ω) (hj : j ∈ a.near i) :
    L.tree.seeds.back (a.seen z i,w) (a.rank z i j) = a.rank z j i :=
  back_rank z hj

theorem Linked.outside (h : Linked L a z i u w) (hj : j ∈ a.near i) (τ : ℝ) (r : ℕ) :
    Match τ r (Direct.branch a u i j)
      (outward L.tree.random (a.seen z i,w) (a.rank z i j)) := by
  induction r generalizing i j w with
  | zero => rfl
  | succ r ih =>
    rw [Match]
    refine ⟨rfl, offPort z hj, fun k => ?_⟩
    have hk : k.val ∈ a.near i := (mem_erase.mp k.property).2
    refine ⟨?_,?_⟩
    · change Seen τ (a.w i k.val,u (key i k.val)) _
      rw [tag_match h hk]
      exact ⟨rfl,rfl,fun _ => rfl⟩
    · change Match τ r (next (Direct.branch a u i j) k.val)
        (next (outward L.tree.random (a.seen z i,w) (a.rank z i j)) (a.rank z i k.val))
      rw [Direct.shift]
      erw [OrderBall.forward,forward_port L z w hk,backward_port L z w hk]
      exact ih (h.shift hk) (a.sym _ _ hk)

theorem Linked.input (h : Linked L a z i u w) (hj : j ∈ a.near i) (r : ℕ) :
    Same r (Direct.view a u i j) (OrderBall.input L.tree.random (a.seen z i,w) (a.rank z i j)) := by
  refine ⟨?_, Or.inl ⟨h.outside hj _ _,?_⟩⟩
  · have he := tag_match h hj
    exact ⟨congrArg Prod.fst he,congrArg (fun m => m.2.1) he,fun _ => congrArg (fun m => m.2.2) he⟩
  · unfold OrderBall.input
    dsimp only
    erw [forward_port L z w hj,backward_port L z w hj]
    exact (h.shift hj).outside (a.sym _ _ hj) _ _

theorem Linked.probability (h : Linked L a z i u w) (R : Rule r) (hj : j ∈ a.near i) :
    (R.run L.tree).p (a.seen z i,w) (a.rank z i j) = Direct.probability R a u i j :=
  (R.invariant (h.input hj r)).symm

end
end Bethe.Net.Bond
