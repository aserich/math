module
public import Occupy.Graph

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L l : ℕ}
variable {e : Ports n d ≃ Ports m k} {G : Graph n m}
open scoped Classical

def plug (a : Orders G d) (b : Orders (flipG G) k) (p : Ports n d) : Ports m k :=
  let v := a p.1 p.2
  (v.val,(b v.val).symm ⟨p.1,v.property⟩)

theorem plug_iff (a : Orders G d) (b : Orders (flipG G) k) (p : Ports n d) (q : Ports m k) :
    plug a b p = q ↔ (a p.1 p.2).val = q.1 ∧ (b q.1 q.2).val = p.1 := by
  constructor
  · rintro rfl
    exact ⟨rfl,congrArg Subtype.val ((b _).apply_symm_apply
      (⟨p.1,(a p.1 p.2).property⟩ : {i // flipG G (a p.1 p.2).val i = true}))⟩
  · rcases q with ⟨j,y⟩
    rintro ⟨hj,h⟩
    change (a p.1 p.2).val = j at hj
    subst j
    refine Prod.ext rfl ?_
    exact (Equiv.symm_apply_eq _).mpr (Subtype.ext h.symm)

def wireOf (a : Orders G d) (b : Orders (flipG G) k) : Ports n d ≃ Ports m k where
  toFun := plug a b
  invFun := plug b a
  left_inv := fun _ => (plug_iff b a _ _).mpr ((plug_iff a b _ _).mp rfl).symm
  right_inv := fun _ => (plug_iff a b _ _).mpr ((plug_iff b a _ _).mp rfl).symm

theorem node_wire (a : Orders G d) (b : Orders (flipG G) k) (i : Fin n) (x : Fin d) :
    toNode (wireOf a b) i x = (a i x).val := rfl
theorem node_symm_wire (a : Orders G d) (b : Orders (flipG G) k) (j : Fin m) (y : Fin k) :
    toNode (wireOf a b).symm j y = (b j y).val := rfl

theorem simple_wire (a : Orders G d) (b : Orders (flipG G) k) :
    Simple (wireOf a b) :=
  fun i _ _ he => (a i).injective (Subtype.ext he)

theorem graph_wire (a : Orders G d) (b : Orders (flipG G) k) :
    adj (wireOf a b) = G := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [adj_iff]
  constructor
  · rintro ⟨x,hx⟩
    rw [← hx]
    exact (a i x).property
  · intro h
    exact ⟨(a i).symm ⟨j,h⟩,by rw [node_wire,Equiv.apply_symm_apply]⟩

theorem wire_fiber (hG : G ∈ graphs n m d k) :
    ((univ.filter (fun e : Ports n d ≃ Ports m k => Simple e)).filter
      (fun e => adj e = G)).card = d.factorial^n * k.factorial^m := by
  obtain ⟨ha,hb⟩ := in_graphs.mp hG
  rw [← orders_card ha,← orders_card hb,← Fintype.card_prod,← card_univ]
  symm
  refine card_bij (fun p _ => wireOf p.1 p.2) ?_ ?_ ?_
  · intro p _
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,simple_wire _ _⟩,graph_wire _ _⟩
  · rintro ⟨a,b⟩ _ ⟨u,v⟩ _ h
    change wireOf a b = wireOf u v at h
    apply Prod.ext
    · funext i
      exact Equiv.ext fun x => Subtype.ext (congrArg (fun e => toNode e i x) h)
    · funext j
      exact Equiv.ext fun y => Subtype.ext (congrArg (fun e : Ports n d ≃ Ports m k => toNode e.symm j y) h)
  · intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    have hs := (mem_filter.mp he).2
    have hg : adj e.symm = flipG G := by rw [reverse_adj,h]
    let a := orderOf hs h
    let b := orderOf hs.reverse hg
    refine ⟨(a,b),mem_univ _,Equiv.ext fun p => (plug_iff a b p (e p)).mpr ⟨rfl,?_⟩⟩
    change (e.symm (e p)).1 = p.1
    rw [Equiv.symm_apply_apply]
end
end Occupy
