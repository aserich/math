module
public import Bethe.Bridge

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}


theorem Forest.bridge (h : G.Forest S) (ha : F ⊆ G.inner S) (he : e ∈ G.inner S)
    (he' : e ∉ F) (hl : G.link e v u) : ¬G.conn F v u := by
  intro hc
  have hv : v ∈ S := by
    rcases hl.ends.1 with h|h
    · exact h ▸ (mem_inner.mp he).1
    exact h ▸ (mem_inner.mp he).2
  have hs : G.comp F v ⊆ S := by
    intro j hj
    exact ((mem_comp.mp hj).closed (S:=fun i => i ∈ S) fun f hf =>
      iff_of_true (mem_inner.mp (ha hf)).1 (mem_inner.mp (ha hf)).2).mp hv
  obtain ⟨hu,hw⟩ := forest_count h hs
  have ht : G.inner (G.comp F v) ∩ F = G.inner (G.comp F v) :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  exact he' (mem_inter.mp (ht.symm ▸ hl.inner (mem_comp.mpr (.refl _)) (mem_comp.mpr hc) :
    e ∈ G.inner (G.comp F v) ∩ F)).2

theorem Forest.simple (h : G.Forest S) {y : G.Dart} (ha : y.1 ∈ G.inner S) : G.src y ≠ G.dst y := by
  intro hh
  have hp := h.bridge (empty_subset _) ha (notMem_empty _) (G.dart_link y)
  rw [hh] at hp
  exact hp (.refl _)

theorem same_port (h : G.Forest S) {y z : G.Dart} (hy : y.1 ∈ G.inner S)
    (h0 : G.src z = G.src y) (h1 : z ≠ y) : z.1 ≠ y.1 :=
  child_edge (mem_children.mpr ⟨h1,h0⟩) (h.simple hy)

theorem touch_port (h : G.touch e v) : ∃ z : G.Dart, G.src z = v ∧ z.1 = e :=
  h.elim (fun a => ⟨(e,true),a,rfl⟩) fun a => ⟨(e,false),a,rfl⟩

end
end Bethe.Graph

namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {j : G.V} {S : Finset G.V} {z y : G.Dart}


def treeMsg (D : Finset G.E) (z : G.Dart) := M.localField (D.erase z.1) (G.src z)

theorem neighbor_fixed (h : G.Forest S) (hF : F ⊆ G.inner S) (hz : z.1 ∈ F) (hy : y.1 ∈ F)
    (h0 : G.src z = G.src y) (h1 : z ≠ y) :
    M.receive (M.treeMsg (F.erase z.1)) y = M.receive (M.treeMsg F) y := by
  have he := same_port h (hF hy) h0 h1
  have hn : ¬ G.conn (F.erase y.1) (G.src y) (G.dst y) :=
    h.bridge (Subset.trans (erase_subset ..) hF) (hF hy) (notMem_erase _ _) (G.dart_link y)
  let A := (F.erase y.1).erase z.1
  have ht (f : G.V) (hf : G.touch z.1 f) : ¬G.conn A (G.dst y) f := by
    intro ha
    have hc : G.conn (F.erase y.1) (G.src z) f := by
      have hp := (G.dart_link z).ends.1
      have hh : G.conn (F.erase y.1) (G.left z.1) (G.right z.1) := .edge (mem_erase.mpr ⟨he,hz⟩)
      rcases hp with hp|hp <;> rcases hf with hf|hf <;> rw [← hp,← hf]
      · exact .refl _
      · exact hh
      · exact hh.symm
      · exact .refl _
    rw [h0] at hc
    exact hn (hc.trans (ha.mono (erase_subset ..)).symm)
  have hr := M.outside_mean (F:=A) (e:=z.1) (notMem_erase _ _) (ht _ (Or.inl rfl)) (ht _ (Or.inr rfl))
  simp only [A,insert_erase (mem_erase.mpr ⟨he,hz⟩)] at hr
  rw [receive,receive,treeMsg,treeMsg,fst_rev,src_rev,erase_right_comm]
  unfold localField
  rw [hr]

theorem local_lower (F : Finset G.E) (i : G.V) : M.b i ≤ M.localField F i := by
  apply (spin_strict M.hc).le_iff_le.mp
  rw [local_spin]
  have hh := M.free_subset ∅ (empty_subset F) (M.clr_mono i)
  simpa [law_empty,clr,color,plusMean] using hh

theorem local_isolated (h : ∀ f ∈ F, ¬G.touch f i) :
    M.localField F i = M.b i := by
  apply (spin_strict M.hc).injective
  rw [local_spin]
  suffices M.plusMean i F ∅ = (M.law F ∅).E (fun _ => spin M.c (M.b i)) by rwa [Dist.const] at this
  apply M.law_eq
  intro A hA
  have hc : G.comp A i = {i} := by
    ext j;rw [mem_comp,mem_singleton]
    refine ⟨fun a => (a.closed (S:=fun x => x = i) ?_).mp rfl,fun h => h ▸ conn.refl _⟩
    intro f hf
    have hh := h _ (hA hf)
    exact iff_of_false (fun p => hh (Or.inl p)) (fun p => hh (Or.inr p))
  simp [clr,color,hc]

end
end Bethe.Model
