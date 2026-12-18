module
public import Bethe.Growth

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}

def depth (v u : G.V) := if h : ∃ n, G.close v n u then Nat.find h else 0

theorem depth_le (h : G.close v r u) : depth v u ≤ r := by
  unfold depth
  rw [dite_eq_left (show ∃ n, G.close v n u from ⟨_,h⟩)]
  exact Nat.find_min' _ h

theorem depth_ok (h : G.close v r u) : G.close v (depth v u) u := by
  unfold depth
  rw [dite_eq_left (show ∃ n, G.close v n u from ⟨_,h⟩)]
  exact Nat.find_spec (show ∃ n, G.close v n u from ⟨_,h⟩)

theorem short_path (h : G.close v r u) :
    ∃ A : Finset G.E, A.card ≤ r ∧ G.conn A v u ∧
      ∀ e ∈ A, max (depth v (G.left e)) (depth v (G.right e)) ≤ r ∧
        min (depth v (G.left e)) (depth v (G.right e)) < r := by
  induction h with
  | self => exact ⟨∅,by simp,.refl _,by simp⟩
  | @hop n u z h he ih =>
    obtain ⟨A,ha,hc,hp⟩ := ih
    obtain ⟨e,hl⟩ := he
    refine ⟨insert e A,(card_insert_le ..).trans (Nat.succ_le_succ ha),
      (hc.mono (subset_insert _ _)).trans (hl.conn (mem_insert_self ..)),?_⟩
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · have h1 := depth_le h
      have h2 := depth_le (h.hop (show G.adj u z from ⟨f,hl⟩))
      rcases hl with ⟨hl,hr⟩|⟨hl,hr⟩ <;> rw [hl,hr] <;> omega
    obtain ⟨h1,h2⟩ := hp f hf
    omega

theorem lower_path (h : G.close v r u) (hd : depth v u < depth v z) :
    ∃ A : Finset G.E, A.card ≤ r ∧ G.conn A v u ∧ ∀ e ∈ A, ¬ G.touch e z := by
  obtain ⟨A,ha,hc,hp⟩ := short_path (depth_ok h)
  refine ⟨A,ha.trans (depth_le h),hc,fun e he ht => ?_⟩
  have hh := (hp e he).1
  rcases ht with ht|ht <;> rw [ht] at hh <;> omega

theorem levels_differ (hg : G.GirthAtLeast g) (hr : 2*r+1 < g)
    (he : e ∈ G.inner (G.ball v r)) : depth v (G.left e) ≠ depth v (G.right e) := by
  intro h
  obtain ⟨hl,ht⟩ := mem_inner.mp he
  obtain ⟨A,ha,ha',hA⟩ := short_path (depth_ok (mem_ball.mp hl))
  obtain ⟨B,hb,hb',hB⟩ := short_path (depth_ok (mem_ball.mp ht))
  have he' : e ∉ A ∪ B := by
    intro hi
    rcases mem_union.mp hi with p|p
    · have := (hA e p).2; omega
    have := (hB e p).2; omega
  have hcard : (A ∪ B).card+1 < g := by
    have := card_union_le A B
    have := depth_le (mem_ball.mp hl)
    omega
  exact no_short hg he' hcard ((ha'.symm.mono subset_union_left).trans (hb'.mono subset_union_right))

theorem parent_unique (hg : G.GirthAtLeast g) (hr : 2*r+1 < g)
    (hu : u ∈ G.ball v r) (hz : z ∈ G.ball v r) {i : G.V} (hi : i ∈ G.ball v r)
    (h1 : G.link e u i) (h2 : G.link f z i)
    (hu' : depth v u < depth v i) (hz' : depth v z < depth v i) : e = f := by
  by_contra hn
  have hi' := depth_le (mem_ball.mp hi)
  obtain ⟨A,ha,ha',hA⟩ := lower_path (depth_ok (mem_ball.mp hu)) hu'
  obtain ⟨B,hb,hb',hB⟩ := lower_path (depth_ok (mem_ball.mp hz)) hz'
  have he' : e ∉ insert f (A ∪ B) := by
    intro he
    rcases mem_insert.mp he with he|he
    · exact hn he
    rcases mem_union.mp he with p|p
    · exact hA _ p h1.ends.2
    exact hB _ p h1.ends.2
  have ht := (ha'.symm.mono (subset_union_left (s₂:=B))).trans (hb'.mono subset_union_right)
  have hx := (ht.mono (subset_insert f _)).trans (h2.conn (mem_insert_self ..))
  apply no_short hg he'
  · have := card_union_le A B
    have := card_insert_le f (A ∪ B)
    omega
  rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hx
  exact hx.symm

def farEnd (v : G.V) (e : G.E) :=
  if depth v (G.left e) < depth v (G.right e) then G.right e else G.left e

theorem parent_of (hg : G.GirthAtLeast g) (hr : 2*r+1 < g)
    (hs : S ⊆ G.ball v r) (he : e ∈ G.inner S) :
    farEnd v e ∈ S ∧ ∃ u ∈ S, G.link e u (farEnd v e) ∧ depth v u < depth v (farEnd v e) := by
  have hh := levels_differ hg hr (inner_mono hs he)
  obtain ⟨hl,ht⟩ := mem_inner.mp he
  unfold farEnd; split
  · exact ⟨ht,_,hl,Or.inl ⟨rfl,rfl⟩,by omega⟩
  exact ⟨hl,_,ht,Or.inr ⟨rfl,rfl⟩,by omega⟩

theorem clear_of_girth (hg : G.GirthAtLeast g) (hr : 2*r+1 < g) (v : G.V) :
    G.Forest (G.ball v r) := by
  intro S hs hn
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (depth v) hn
  have hm : Set.MapsTo (farEnd v) ↑(G.inner S) ↑(S.erase i) := by
    intro e he
    obtain ⟨hx,u,hu,_,hp⟩ := parent_of hg hr hs he
    exact mem_erase.mpr ⟨fun heq => (not_lt.mpr (hmin u hu)) (heq ▸ hp),hx⟩
  have hh : Set.InjOn (farEnd v) ↑(G.inner S) := by
    intro e he f hf h
    obtain ⟨hx,u,hu,hl,hp⟩ := parent_of hg hr hs he
    obtain ⟨_,z,hz,hl',hp'⟩ := parent_of hg hr hs hf
    rw [← h] at hl' hp'
    exact parent_unique hg hr (hs hu) (hs hz) (hs hx) hl hl' hp hp'
  exact (card_le_card_of_injOn _ hm hh).trans_lt (card_erase_lt_of_mem hi)

theorem GirthAtLeast.bad_zero (hg : G.GirthAtLeast g) (hr : 2*r+1 < g) : G.badN r = 0 := by
  have he : G.bad r = ∅ := eq_empty_of_forall_notMem fun v h => (mem_bad.mp h) (clear_of_girth hg hr v)
  simp [badN,he]

end
end Bethe.Graph
