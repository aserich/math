module
public import Erasure.Codewords

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}

def consistent (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) (y : Data n d) :=
  (solutions v w σ).filter fun z => received z (erased y) = y

theorem mem_consistent {o : Data n d} :
    x ∈ consistent v w σ o ↔ x ∈ solutions v w σ ∧ received x (erased o) = o :=
  mem_filter

theorem fibre_size (hx : x ∈ solutions v w σ) (s : Mask n d) :
    (consistent v w σ (received x s)).card = (hidden v w σ s).card := by
  apply card_bij (fun y _ => translate x y)
  · intro y hy
    obtain ⟨hl,hh⟩ := mem_consistent.mp hy
    rw [erased_received,received_iff] at hh
    refine mem_hidden.mpr ⟨plus_solution hx hl,fun i hi => ?_⟩
    change (x i.1 i.2 ^^ y i.1 i.2) = false
    rw [hh i hi];simp
  · exact fun _ _ _ _ h => (translate x).injective h
  · intro y hy
    obtain ⟨hl,hh⟩ := mem_hidden.mp hy
    refine ⟨translate x y,mem_consistent.mpr ⟨plus_solution hx hl,?_⟩,sum_self _ _⟩
    rw [erased_received,received_iff]
    intro i hi
    change (x i.1 i.2 ^^ y i.1 i.2) = x i.1 i.2
    rw [hh i hi];simp

def freeBit (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (s : Mask n d) (j : Fin n × Fin d) : Prop :=
  ∃ x ∈ hidden v w σ s, x j.1 j.2 = true

theorem free_erased (h : freeBit v w σ s j) : s j = true := by
  obtain ⟨x,hx,he⟩ := h
  cases hs : s j with
  | false => rw [(mem_hidden.mp hx).2 j hs] at he; contradiction
  | true => rfl

theorem equal_halves (h : freeBit v w σ s j) :
    ((hidden v w σ s).filter fun y => y j.1 j.2 = true).card =
      ((hidden v w σ s).filter fun y => y j.1 j.2 = false).card := by
  obtain ⟨x,hx,he⟩ := h
  apply card_bij (fun y _ => translate x y)
  · intro y hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hide_sum hx hy,?_⟩
    change (x j.1 j.2 ^^ y j.1 j.2) = false
    rw [he,ha];rfl
  · exact fun _ _ _ _ h => (translate x).injective h
  · intro y hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    refine ⟨translate x y,mem_filter.mpr ⟨hide_sum hx hy,?_⟩,sum_self _ _⟩
    change (x j.1 j.2 ^^ y j.1 j.2) = true
    rw [he,ha];rfl

theorem positive_card (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) (s : Mask n d) :
    (0:ℝ) < (hidden v w σ s).card :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨_,zero_mem v w σ s⟩)


end
end OnePool.Erasure
