module
public import Occupy.Pattern

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

abbrev Side (n d : ℕ) := Fin n × Fin d × Fin d
abbrev Rep (n d m k l : ℕ) := ZMod l → Side n d × Side m k
abbrev Pos (l : ℕ) := ZMod l × Bool

namespace Rep
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}

def v (X : Rep n d m k l) (i : ZMod l) := (X i).1.1
def u (X : Rep n d m k l) (i : ZMod l) := (X i).2.1
def x (X : Rep n d m k l) (i : ZMod l) := (X i).1.2.1
def y (X : Rep n d m k l) (i : ZMod l) := (X i).1.2.2
def z (X : Rep n d m k l) (i : ZMod l) := (X i).2.2.1
def w (X : Rep n d m k l) (i : ZMod l) := (X i).2.2.2

def out (X : Rep n d m k l) (i : ZMod l) : Edge n d m k :=
  ((X.v i,X.x i),(X.u i,X.z i))

def back (X : Rep n d m k l) (i : ZMod l) : Edge n d m k :=
  ((X.v (i+1),X.y (i+1)),(X.u i,X.w i))

def edge (X : Rep n d m k l) (p : Pos l) := if p.2 then X.out p.1 else X.back p.1

@[simp] theorem edge_out (X : Rep n d m k l) (i : ZMod l) : X.edge (i,true) = X.out i := rfl
@[simp] theorem edge_back (X : Rep n d m k l) (i : ZMod l) : X.edge (i,false) = X.back i := rfl

structure Sane (X : Rep n d m k l) : Prop where
  iv : Function.Injective X.v
  iu : Function.Injective X.u
  hv : ∀ i, X.x i ≠ X.y i
  hu : ∀ i, X.z i ≠ X.w i

theorem Sane.left (H : X.Sane) :
    Function.Injective (fun p => (X.edge p).1) := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h
  all_goals simp only [edge_out,edge_back,out,back,Prod.mk.injEq,H.iv.eq_iff,
      add_left_inj] at h
  · rw [h.1]
  · exact absurd (h.1 ▸ h.2.symm) (H.hv j)
  · exact absurd (h.1 ▸ h.2) (H.hv _)
  · rw [h.1]

theorem Sane.right (H : X.Sane) :
    Function.Injective (fun p => (X.edge p).2) := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h
  all_goals simp only [edge_out,edge_back,out,back,Prod.mk.injEq,H.iu.eq_iff] at h
  · rw [h.1]
  · exact absurd (h.1 ▸ h.2.symm) (H.hu j)
  · exact absurd (h.1 ▸ h.2) (H.hu _)
  · rw [h.1]

theorem Sane.inj (H : X.Sane) : Function.Injective X.edge :=
  fun _ _ h => H.left (congrArg Prod.fst h)

theorem Sane.ne (H : X.Sane) (i j : ZMod l) : X.out i ≠ X.back j := by
  intro h
  have he : (i,true) = (j,false) := H.inj h
  simp at he

variable [NeZero l]
def edges (X : Rep n d m k l) : Pattern n d m k := univ.image X.edge
theorem mem_edges : a ∈ X.edges ↔ ∃ i, X.out i = a ∨ X.back i = a := by
  simp [edges,Pos,edge]
  grind

theorem out_mem (X : Rep n d m k l) (i : ZMod l) : X.out i ∈ X.edges :=
  mem_edges.mpr ⟨i,Or.inl rfl⟩
theorem back_mem (X : Rep n d m k l) (i : ZMod l) : X.back i ∈ X.edges :=
  mem_edges.mpr ⟨i,Or.inr rfl⟩

theorem Sane.card (H : X.Sane) : X.edges.card = 2*l := by
  rw [edges,card_image_of_injective _ H.inj,card_univ,Fintype.card_prod,
      ZMod.card,Fintype.card_bool,mul_comm]

theorem Sane.valid {C : Type} {f : Ports n d → C} {g : Ports m k → C}
    (H : X.Sane) (hc : agrees X.edges f g) : Valid X.edges f g := by
  refine ⟨?_,?_,hc⟩
  all_goals
    intro p hp q hq h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  · exact congrArg X.edge (H.left h)
  · exact congrArg X.edge (H.right h)
end Rep
end
end Occupy
