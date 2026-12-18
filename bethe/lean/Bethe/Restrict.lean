module
public import Bethe.Deletion
public import Bethe.LiftLimit

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}


abbrev keepEdges (G : Graph) (F : Finset G.E) : Graph where
  V := G.V
  E := ↥F
  left e := G.left e.val
  right e := G.right e.val

def includeEdge (F : Finset G.E) : ↥F ↪ G.E := ⟨Subtype.val,Subtype.val_injective⟩

theorem sub_conn (H : Finset ↥F) :
    (G.keepEdges F).conn H v u ↔ G.conn (H.map (includeEdge F)) v u := by
  have he : (fun v u : G.V => ∃ e ∈ H, G.left e.val = v ∧ G.right e.val = u) =
      (fun v u => ∃ e ∈ H.map (includeEdge F), G.left e = v ∧ G.right e = u) := by
    funext v u
    apply propext
    constructor
    · rintro ⟨e,he,h⟩;exact ⟨_,mem_map_of_mem _ he,h⟩
    rintro ⟨j,hj,h⟩;obtain ⟨e,he,rfl⟩ := mem_map.mp hj;exact ⟨_,he,h⟩
  exact iff_of_eq (congrArg (fun a => Relation.EqvGen a v u) he)

theorem sub_comp (H : Finset ↥F) (v : G.V) :
    (G.keepEdges F).comp H v = G.comp (H.map (includeEdge F)) v := by
  ext u;exact mem_comp.trans ((sub_conn H).trans mem_comp.symm)

theorem sub_comps (H : Finset ↥F) :
    (G.keepEdges F).comps H = G.comps (H.map (includeEdge F)) :=
  congrArg (univ.image ·) (funext (sub_comp H))

theorem sub_weight (H : Finset ↥F) (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) :
    (G.keepEdges F).weight c b (fun e => w e.val) H = G.weight c b w (H.map (includeEdge F)) := by
  rw [weight,weight,prod_map,clusters,clusters,sub_comps];rfl

theorem sub_Z (F : Finset G.E) (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) :
    (G.keepEdges F).Z c b (fun e => w e.val) = G.Zsub c b w F := by
  rw [Z,Zsub]
  refine sum_bij (fun H _ => H.map (includeEdge F)) ?_ ?_ ?_ (fun H _ => sub_weight _ _ _ _)
  · intro H _
    refine mem_powerset.mpr (fun e he => ?_)
    obtain ⟨a,_,rfl⟩ := mem_map.mp he;exact a.property
  · intro H _ J _ h
    exact Finset.map_injective _ h
  intro A hA
  refine ⟨F.attach.filter (fun e => e.val ∈ A),mem_univ _,?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨j,hj,rfl⟩ := mem_map.mp he
    exact (mem_filter.mp hj).2
  intro he
  exact mem_map.mpr ⟨⟨e,mem_powerset.mp hA he⟩,mem_filter.mpr ⟨mem_attach ..,he⟩,rfl⟩

theorem sub_sum {X : Type*} [AddCommMonoid X] (F : Finset G.E) (f : G.E → X) :
    (∑ e : ↥F, f e.val) = ∑ e ∈ F, f e := sum_attach F f

theorem sub_degree (F : Finset G.E) (v : G.V) :
    (G.keepEdges F).degree v = ∑ e ∈ F, G.inc v e := sub_sum F (G.inc v)

theorem sub_bad (F : Finset G.E) (r : ℕ) : (G.keepEdges F).badN r ≤ G.badN r := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro v hv
  refine mem_bad.mpr fun h => mem_bad.mp hv (fun S hs hn => ?_)
  have hl : S ⊆ G.ball v r := by
    intro u hu
    refine mem_ball.mpr ((mem_ball.mp (hs hu)).map (f:=id) ?_)
    rintro i j ⟨e,he⟩;exact ⟨e.val,he⟩
  have hh : ((G.keepEdges F).inner S).map (includeEdge F) ⊆ G.inner S := by
    intro e he;obtain ⟨j,hj,rfl⟩ := mem_map.mp he
    exact mem_inner.mpr (mem_inner.mp hj)
  simpa only [card_map] using (card_le_card hh).trans_lt (h _ hl hn)

end
end Bethe.Graph
