module
public import Bethe.World

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable (T : Tree)

def onward (v : T.V) (i : ℕ) := (T.ports (T.move v i)).erase (T.back v i)

def walks (v : T.V) (s : Finset ℕ) : List ℕ → Prop
  | [] => True
  | i::l => i ∈ s ∧ walks (T.move v i) (T.onward v i) l

/-- Vertices of the unfolded tree, one reduced word per vertex. -/
abbrev Vertex (v : T.V) := {l : List ℕ // T.walks v (T.ports v) l}

def layers : ℕ → T.V → Finset ℕ → Finset (List ℕ)
  | 0, _, _ => ∅
  | r+1, v, s => insert [] <| s.biUnion fun i =>
      (layers r (T.move v i) (T.onward v i)).image (List.cons i)

theorem mem_layers (r : ℕ) (v : T.V) (s : Finset ℕ) (l : List ℕ) :
    l ∈ T.layers r v s ↔ T.walks v s l ∧ l.length < r := by
  induction r generalizing v s l with
  | zero => simp [layers]
  | succ r ih =>
    cases l with
    | nil => simp [layers,walks]
    | cons i l => simp [layers,walks,ih,and_assoc]

theorem sum_layers {A : Type} [AddCommMonoid A] (r : ℕ) (v : T.V)
    (s : Finset ℕ) (f : List ℕ → A) :
    (∑ l ∈ T.layers (r+1) v s, f l) =
      f [] + ∑ i ∈ s, ∑ l ∈ T.layers r (T.move v i) (T.onward v i), f (i::l) := by
  rw [layers,sum_insert (by simp),sum_biUnion]
  · congr 1; apply sum_congr rfl
    intro i hi
    rw [sum_image (by intro a _ b _ he;exact (List.cons.inj he).2)]
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro l hi hj
  obtain ⟨a,_,he⟩ := mem_image.mp hi
  obtain ⟨b,_,hf⟩ := mem_image.mp hj
  exact hij (List.cons.inj (he.trans hf.symm)).1

theorem over_tree (v : T.V) (f : List ℕ → ℝ≥0∞) :
    (∑' l : T.Vertex v, f l.val) =
      ⨆ r : ℕ, ∑ l ∈ T.layers (r+1) v (T.ports v), f l := by
  let s (r : ℕ) := (T.layers (r+1) v (T.ports v)).subtype (T.walks v (T.ports v))
  have hs (t : Finset (T.Vertex v)) : ∃ r, t ⊆ s r := by
    refine ⟨t.sup fun l => l.val.length,?_⟩
    intro l hl
    unfold s; rw [Finset.mem_subtype,mem_layers]
    exact ⟨l.property,Nat.lt_succ_of_le (le_sup (f:=fun a : T.Vertex v => a.val.length) hl)⟩
  rw [tsum_eq_iSup_sum' s hs]
  apply iSup_congr
  intro r
  exact sum_subtype_of_mem f (fun l h => ((T.mem_layers _ _ _ l).mp h).1)

end
end Bethe.Tree
