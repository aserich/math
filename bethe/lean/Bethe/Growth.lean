module
public import Bethe.Geometry

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}

theorem link.rev (h : G.link e v u) : G.link e u v := Or.symm h
theorem link.ends (h : G.link e v u) : G.touch e v ∧ G.touch e u := by
  unfold link at h; unfold touch; tauto

theorem link.conn (h : G.link e v u) (he : e ∈ A) : G.conn A v u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Graph.conn.edge he
  exact (Graph.conn.edge he).symm

theorem link.inner (h : G.link e v u) (hv : v ∈ S) (hu : u ∈ S) : e ∈ G.inner S := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_inner.mpr ⟨hv,hu⟩
  exact mem_inner.mpr ⟨hu,hv⟩

theorem escapes (hv : v ∈ S) (hp : ¬ G.comp A v ⊆ S) :
    ∃ i ∈ S, ∃ j ∉ S, ∃ e ∈ A, G.link e i j := by
  by_contra hn
  apply hp
  intro u hu
  apply ((mem_comp.mp hu).closed (S:=fun i => i ∈ S) ?_).mp hv
  intro e he
  constructor
  · intro hl
    exact of_not_not fun hr => hn ⟨_,hl,_,hr,e,he,Or.inl ⟨rfl,rfl⟩⟩
  intro hr
  exact of_not_not fun hl => hn ⟨_,hr,_,hl,e,he,Or.inr ⟨rfl,rfl⟩⟩

theorem growth (A : Finset G.E) (v : G.V) {k : ℕ} (hk : k < (G.comp A v).card) :
    ∃ S ⊆ G.comp A v, v ∈ S ∧ S ⊆ G.ball v k ∧ S.card = k+1 ∧
      k ≤ (G.inner S ∩ A).card := by
  induction k with
  | zero =>
    refine ⟨{v},singleton_subset_iff.mpr (mem_comp.mpr (.refl _)),mem_singleton_self _,
      singleton_subset_iff.mpr (in_ball _ _),card_singleton _,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨S,hS,hv,hs,hn,ht⟩ := ih (by omega)
    have hp : ¬ G.comp A v ⊆ S := fun h => by have := card_le_card h; omega
    obtain ⟨i,hi,j,hj,e,he,hl⟩ := escapes hv hp
    have hj' := mem_comp.mpr ((mem_comp.mp (hS hi)).trans (hl.conn he))
    have hh : e ∉ G.inner S ∩ A := by
      intro h
      obtain ⟨h1,h2⟩ := mem_inner.mp (mem_inter.mp h).1
      exact hj (hl.ends.2.elim (fun h => h ▸ h1) (fun h => h ▸ h2))
    refine ⟨insert j S,insert_subset hj' hS,mem_insert_of_mem hv,?_,card_insert_of_notMem hj |>.trans
      (congrArg (· + 1) hn),?_⟩
    · apply insert_subset
      · exact mem_ball.mpr ((mem_ball.mp (hs hi)).hop ⟨e,hl⟩)
      exact fun i h => mem_ball.mpr ((mem_ball.mp (hs h)).mono (Nat.le_succ _))
    have ha : insert e (G.inner S ∩ A) ⊆ G.inner (insert j S) ∩ A := by
      apply insert_subset
      · exact mem_inter.mpr ⟨hl.inner (mem_insert_of_mem hi) (mem_insert_self ..),he⟩
      exact inter_subset_inter (inner_mono (subset_insert _ _)) (Subset.refl _)
    have hq := card_le_card ha
    rw [card_insert_of_notMem hh] at hq
    omega

theorem component_size (A : Finset G.E) (v : G.V) :
    (G.comp A v).card ≤ (G.inner (G.comp A v) ∩ A).card + 1 ∧
    G.comp A v ⊆ G.ball v ((G.comp A v).card-1) := by
  have hp := comp_pos A v
  obtain ⟨S,hs,_,ha,hk,ht⟩ := growth A v (k:=(G.comp A v).card-1) (by omega)
  have he := eq_of_subset_of_card_le hs (by omega)
  rw [he] at ha ht
  exact ⟨by omega,ha⟩

theorem component_card (A : Finset G.E) (v : G.V) : (G.comp A v).card ≤ A.card+1 :=
  (component_size A v).1.trans (Nat.add_le_add_right (card_le_card inter_subset_right) _)

theorem comp_close (h : G.conn A v u) (hr : (G.comp A v).card ≤ r+1) : G.close v r u :=
  (mem_ball.mp ((component_size _ _).2 (mem_comp.mpr h))).mono (by omega)

theorem forest_count (h : G.Forest S) (hs : G.comp A v ⊆ S) :
    (G.inner (G.comp A v)).card + 1 = (G.comp A v).card ∧
    (G.inner (G.comp A v) ∩ A).card + 1 = (G.comp A v).card := by
  have hp := h _ hs (card_pos.mp (comp_pos A v))
  have ht := (component_size A v).1
  have hq : (G.inner (G.comp A v) ∩ A).card ≤ (G.inner (G.comp A v)).card :=
    card_le_card inter_subset_left
  omega

theorem no_short (hg : G.GirthAtLeast g) (he : e ∉ A) (ha : A.card+1 < g) :
    ¬ G.conn A (G.left e) (G.right e) := by
  intro h
  let S := G.comp A (G.left e)
  have hp := hg S (card_pos.mp (comp_pos _ _)) ((component_card _ _).trans_lt ha)
  have hi : insert e (G.inner S ∩ A) ⊆ G.inner S := insert_subset
    (mem_inner.mpr ⟨mem_comp.mpr (.refl _),mem_comp.mpr h⟩) inter_subset_left
  have hc := card_le_card hi
  rw [card_insert_of_notMem (by simp [he])] at hc
  exact (not_le.mpr hp) ((component_size A (G.left e)).1.trans hc)

end
end Bethe.Graph
