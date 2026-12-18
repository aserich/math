module
public import Bethe.Geometry
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset
open scoped Classical

variable {G : Graph} {S T : Finset G.V} {n g : ℕ}


def circuitNext (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1,h⟩ else ⟨0,Nat.zero_lt_of_lt i.isLt⟩

/-- A simple undirected cycle, including loops of length one and
parallel pairs of length two. Both lists are injective. -/
structure Cycle (G : Graph) (n : ℕ) where
  positive : 0 < n
  v : Fin n ↪ G.V
  e : Fin n ↪ G.E
  step : ∀ i, G.link (e i) (v i) (v (circuitNext i))

def Cycle.inside (C : G.Cycle n) (S : Finset G.V) := ∀ i, C.v i ∈ S

def cyclic (G : Graph) (S : Finset G.V) := ∃ n, ∃ C : G.Cycle n, C.inside S

theorem Cycle.dense (C : G.Cycle n) :
    ∃ U : Finset G.V, U.card = n ∧ n ≤ (G.inner U).card ∧ ∀ S, C.inside S → U ⊆ S := by
  let U := univ.map C.v
  have hv (i) : C.v i ∈ U := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have he : univ.map C.e ⊆ G.inner U := by
    intro e h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    apply mem_inner.mpr
    rcases C.step i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> exact ⟨hv _,hv _⟩
  refine ⟨U,by simp [U],by simpa using card_le_card he,?_⟩
  intro S hs v h
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  exact hs i

theorem Cycle.length_le {C : G.Cycle n} (h : C.inside S) : n ≤ S.card := by
  obtain ⟨U,hu,_,hU⟩ := C.dense
  exact hu.symm.trans_le (card_le_card (hU S h))

theorem cycle_loop {e : G.E} (h : G.left e = G.right e) (hS : G.left e ∈ S) : G.cyclic S :=
  ⟨1,⟨one_pos,⟨fun _ => G.left e,fun _ _ _ => Subsingleton.elim ..⟩,
    ⟨fun _ => e,fun _ _ _ => Subsingleton.elim ..⟩,fun _ => Or.inl ⟨rfl,h.symm⟩⟩,fun _ => hS⟩

def continues (G : Graph) (T : Finset G.V) :=
  ∀ v ∈ T, ∀ e : G.E, ∃ f ∈ G.inner T, G.touch f v ∧ f ≠ e

/-- Prune a vertex of degree at most one at each step. -/
theorem prune (hn : S.Nonempty) (hd : S.card ≤ (G.inner S).card)
    (hl : ∀ e ∈ G.inner S, G.left e ≠ G.right e) :
    ∃ T ⊆ S, T.Nonempty ∧ G.continues T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hc : G.continues S
    · exact ⟨S,Subset.rfl,hn,hc⟩
    unfold continues at hc
    push Not at hc
    obtain ⟨v,hv,e,he⟩ := hc
    have hu : G.inner S ⊆ insert e (G.inner (S.erase v)) := by
      intro f hf
      by_cases h : G.touch f v
      · exact mem_insert.mpr (.inl (he f hf h))
      obtain ⟨ha,hb⟩ := mem_inner.mp hf
      exact mem_insert_of_mem (mem_inner.mpr
        ⟨mem_erase.mpr ⟨fun h₁ => h (.inl h₁),ha⟩,
         mem_erase.mpr ⟨fun h₂ => h (.inr h₂),hb⟩⟩)
    have hcard := (card_le_card hu).trans (card_insert_le ..)
    have hs : (S.erase v).Nonempty := by
      obtain ⟨f,hf⟩ := card_pos.mp ((card_pos.mpr hn).trans_le hd)
      obtain ⟨ha,hb⟩ := mem_inner.mp hf
      by_cases h : G.left f = v
      · exact ⟨_,mem_erase.mpr ⟨fun ht => hl f hf (h.trans ht.symm),hb⟩⟩
      exact ⟨_,mem_erase.mpr ⟨h,ha⟩⟩
    have he' : (S.erase v).card ≤ (G.inner (S.erase v)).card := by rw [card_erase_of_mem hv];omega
    obtain ⟨T,ht,h₁,h₂⟩ := ih (S.erase v) (erase_ssubset hv) hs he'
      (fun f hf => hl f (inner_mono (erase_subset _ _) hf))
    exact ⟨T,Subset.trans ht (erase_subset _ _),h₁,h₂⟩

theorem continues.walk (h : G.continues S) (hn : S.Nonempty) (e : G.E) :
    ∃ (v : ℕ → G.V) (f : ℕ → G.E), ∀ i, v i ∈ S ∧ G.link (f i) (v i) (v (i+1)) ∧
      f (i+1) ≠ f i := by
  have step (x : ↥S × G.E) :
      ∃ y : ↥S × G.E, G.link y.2 x.1.val y.1.val ∧ y.2 ≠ x.2 := by
    obtain ⟨f,hf,ha,hne⟩ := h x.1 x.1.property x.2
    rcases ha with hl|hr
    · exact ⟨(⟨_,(mem_inner.mp hf).2⟩,f),Or.inl ⟨hl,rfl⟩,hne⟩
    exact ⟨(⟨_,(mem_inner.mp hf).1⟩,f),Or.inr ⟨rfl,hr⟩,hne⟩
  choose F hF using step
  obtain ⟨v,hv⟩ := hn
  let path (i : ℕ) := F^[i] (⟨v,hv⟩,e)
  have he (i : ℕ) : path (i+1) = F (path i) := Function.iterate_succ_apply' F i _
  refine ⟨fun i => (path i).1.val,fun i => (path (i+1)).2,fun i => ⟨(path i).1.property,?_,?_⟩⟩
  · dsimp only; rw [he i];exact (hF _).1
  dsimp only; rw [he (i+1)];exact (hF _).2

end
end Bethe.Graph
