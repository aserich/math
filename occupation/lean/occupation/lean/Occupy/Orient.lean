module
public import Occupy.DegreeTwo

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}

namespace Rep

def start (X : Rep n d m k l) (j : ZMod l) : Rep n d m k l :=
  fun i => X (j+i)

def flip (X : Rep n d m k l) (j : ZMod l) : Rep n d m k l :=
  fun i => ((X.v (j+1-i),X.y (j+1-i),X.x (j+1-i)),(X.u (j-i),X.w (j-i),X.z (j-i)))

theorem Sane.start (H : X.Sane) (j : ZMod l) : (X.start j).Sane :=
  ⟨fun _ _ h => add_left_cancel (H.iv h), fun _ _ h => add_left_cancel (H.iu h),
   fun _ => H.hv _,fun _ => H.hu _⟩

theorem Sane.flip (H : X.Sane) (j : ZMod l) : (X.flip j).Sane :=
  ⟨fun _ _ h => sub_right_inj.mp (H.iv h), fun _ _ h => sub_right_inj.mp (H.iu h),
   fun _ => (H.hv _).symm,fun _ => (H.hu _).symm⟩

@[simp] theorem start_out (X : Rep n d m k l) (j i : ZMod l) :
    (X.start j).out i = X.out (j+i) := rfl
@[simp] theorem start_back (X : Rep n d m k l) (j i : ZMod l) :
    (X.start j).back i = X.back (j+i) := by
  simp [back,start,v,y,u,w,add_assoc]
@[simp] theorem flip_out (X : Rep n d m k l) (j i : ZMod l) :
    (X.flip j).out i = X.back (j-i) := by
  change ((X.v (j+1-i),X.y (j+1-i)),(X.u (j-i),X.w (j-i))) = _
  rw [show j+1-i=j-i+1 by abel]
  rfl
@[simp] theorem flip_back (X : Rep n d m k l) (j i : ZMod l) :
    (X.flip j).back i = X.out (j-i) := by
  change ((X.v (j+1-(i+1)),X.x (j+1-(i+1))),(X.u (j-i),X.z (j-i))) = _
  rw [show j+1-(i+1)=j-i by abel]
  rfl

variable [NeZero l]
theorem Sane.orient (H : X.Sane) (ha : a ∈ X.edges) :
    ∃ Y : Rep n d m k l, Y.Sane ∧ Y.edges = X.edges ∧ Y.out 0 = a := by
  obtain ⟨j,rfl|rfl⟩ := mem_edges.mp ha
  · refine ⟨X.start j,H.start _,eq_of_subset_of_card_le ?_ ?_,by simp⟩
    · intro p hp
      obtain ⟨i,rfl|rfl⟩ := mem_edges.mp hp
      · exact X.out_mem _
      · rw [start_back]; exact X.back_mem _
    · rw [(H.start _).card,H.card]
  · refine ⟨X.flip j,H.flip _,eq_of_subset_of_card_le ?_ ?_,by simp⟩
    · intro p hp
      obtain ⟨i,rfl|rfl⟩ := mem_edges.mp hp
      · rw [flip_out]; exact X.back_mem _
      · rw [flip_back]; exact X.out_mem _
    · rw [(H.flip _).card,H.card]
end Rep
end
end Occupy
