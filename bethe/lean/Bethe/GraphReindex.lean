module
public import Bethe.LiftPressure
public import Bethe.PortMap

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

/-- Reindexing vertices and edges may independently reverse any of the
endpoint orderings used to encode the undirected multigraph. -/
structure Reindex (G H : Graph) where
  v : G.V ≃ H.V
  e : G.E ≃ H.E
  ends : ∀ t, H.link (e t) (v (G.left t)) (v (G.right t))

namespace Reindex
variable {G H : Graph} (E : Reindex G H)

def symm : Reindex H G where
  v := E.v.symm
  e := E.e.symm
  ends := by
    intro t
    obtain ⟨s,rfl⟩ := E.e.surjective t
    rcases E.ends s with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl (by simp [a,b])
    exact Or.inr (by simp [a,b])

theorem paths {A : Finset G.E} {i j : G.V} (h : G.conn A i j) :
    H.conn (E.e.finsetCongr A) (E.v i) (E.v j) := by
  induction h with
  | rel i j h =>
    obtain ⟨t,ht,rfl,rfl⟩ := h
    have hh : H.conn (E.e.finsetCongr A) (H.left (E.e t)) (H.right (E.e t)) :=
      conn.edge (mem_map.mpr ⟨t,ht,rfl⟩)
    rcases E.ends t with ⟨a,b⟩|⟨a,b⟩
    · rwa [a,b] at hh
    rw [a,b] at hh
    exact hh.symm
  | refl => exact conn.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

theorem component (A : Finset G.E) (i : G.V) :
    E.v.finsetCongr (G.comp A i) = H.comp (E.e.finsetCongr A) (E.v i) := by
  ext u
  obtain ⟨j,rfl⟩ := E.v.surjective u
  rw [Equiv.finsetCongr_apply,mem_map,mem_comp]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain rfl : v = j := E.v.injective he
    exact E.paths (mem_comp.mp hv)
  intro h
  refine ⟨j,mem_comp.mpr ?_,rfl⟩
  have ht := E.symm.paths h
  change G.conn (E.e.finsetCongr.symm (E.e.finsetCongr A))
    (E.v.symm (E.v i)) (E.v.symm (E.v j)) at ht
  simpa only [Equiv.symm_apply_apply] using ht

theorem components (A : Finset G.E) :
    (G.comps A).map E.v.finsetCongr.toEmbedding = H.comps (E.e.finsetCongr A) := by
  ext S
  rw [mem_map,comps,comps,mem_image]
  constructor
  · rintro ⟨I,hI,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hI
    exact ⟨E.v i,mem_univ _,(E.component A i).symm⟩
  rintro ⟨i,_,rfl⟩
  obtain ⟨j,rfl⟩ := E.v.surjective i
  exact ⟨G.comp A j,mem_image_of_mem _ (mem_univ j),E.component A j⟩

theorem partition (c : ℝ) (b : H.V → ℝ) (w : H.E → ℝ) :
    G.Z c (b ∘ E.v) (w ∘ E.e) = H.Z c b w := by
  unfold Z
  rw [← E.e.finsetCongr.sum_comp (H.weight c b w)]
  refine sum_congr rfl fun A _ => ?_
  unfold weight clusters
  rw [← E.components A,prod_map,Equiv.finsetCongr_apply,prod_map]
  congr 1
  apply prod_congr rfl
  intro S _
  change _ = exp (∑ i ∈ E.v.finsetCongr S, b i) + c
  rw [Equiv.finsetCongr_apply,sum_map]
  rfl

theorem pressure (c : ℝ) (b : H.V → ℝ) (w : H.E → ℝ) :
    G.P c (b ∘ E.v) (w ∘ E.e) = H.P c b w := by
  rw [P,P,E.partition,← E.e.sum_comp (fun j => log (1+w j)),n,n,Fintype.card_congr E.v]
  rfl

theorem trial_value {c : ℝ} (hc : 0 < c) (b : H.V → ℝ) {w : H.E → ℝ} (hw : 0 ≤ w)
    {p : H.V → ℝ} (hp : Trial (G:=H) c p) :
    G.value c (b ∘ E.v) (w ∘ E.e) (p ∘ E.v) = H.value c b w p := by
  rw [value,value,bulk,bulk,n,n,Fintype.card_congr E.v,
    ← E.v.sum_comp (fun i => site c (b i) (p i)),
    ← E.e.sum_comp (fun j => K c (w j) (p (H.left j)) (p (H.right j)))]
  congr 2
  refine sum_congr rfl fun t _ => ?_
  rcases E.ends t with ⟨a,d⟩|⟨a,d⟩
  · rw [a,d]; rfl
  rw [a,d]
  exact K_symm hc (hw _) ((hp _).unit hc) ((hp _).unit hc)

theorem bethe {c : ℝ} (hc : 0 < c) (b : H.V → ℝ) {w : H.E → ℝ} (hw : 0 ≤ w) :
    G.Bval c (b ∘ E.v) (w ∘ E.e) = H.Bval c b w := by
  unfold Bval
  congr 1
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    have ht : Trial (G:=H) c (p ∘ E.v.symm) := fun _ => hp _
    refine ⟨_,ht,?_⟩
    rw [← E.trial_value hc b hw ht,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  rintro ⟨p,hp,rfl⟩
  exact ⟨p ∘ E.v,fun _ => hp _,E.trial_value hc b hw hp⟩

end Reindex
end
end Bethe.Graph
