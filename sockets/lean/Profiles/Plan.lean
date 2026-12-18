module
public import Profiles.Names

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z W P R : Type}

variable [Fintype Q] {a : X → Owner T Q b} {r : Y → Check T Q b}
  {a' : Z → Owner T Q b} {r' : W → Check T Q b} {t : S → T} {u : R → T}

structure Plan (a : X → Owner T Q b) (r : Y → Check T Q b) (t : S → T) where
  vars : Names (Owner.toSlots ∘ a) t
  rows : Names (Check.toSlots ∘ r) t

namespace Plan

def places (P : Plan a r t) (e : Deck t) : Places (X := X) r :=
  fun i j => P.vars.owner (e.val (P.rows.number ⟨i,j⟩))

def average [Fintype S] [Fintype X] [DecidableEq X] [Fintype Y]
    (P : Plan a r t) (q : Quantity) :=
  (shuffle t).E fun e => q.fixed a r (P.places e)

theorem bound [Fintype S] [Fintype X] [DecidableEq X] [Fintype Y]
    (P : Plan a r t) (q : Quantity) :
    |P.average q| ≤ 4*b*((Fintype.card X:ℝ) + Fintype.card Y) :=
  abs_average fun _ _ => q.fixed_bound _ _ _

end Plan

/-- Among the selected rows, discard one row for each of its ports
    landing outside the selected source list. Use each missing port at
    most once, even when a row sees the same owner several times. -/
theorem prune [Fintype J] [Fintype I] [Fintype R]
    (p : I ↪ R) (d : J → ℕ) (g : (Σ j, Fin (d j)) ↪ R) :
    ∃ B : Finset J, Fintype.card J - B.card ≤ Fintype.card R - Fintype.card I ∧
      ∀ j ∈ B, ∀ k, ∃ i, g ⟨j,k⟩ = p i := by
  classical
  let ok (j) := ∀ k, ∃ i, g ⟨j,k⟩ = p i
  have hn (j : {j // ¬ ok j}) : ∃ k, g ⟨j.val,k⟩ ∉ Set.range p := by
    obtain ⟨k,hk⟩ := not_forall.mp j.property
    exact ⟨k,fun ⟨i,h⟩ => hk ⟨i,h.symm⟩⟩
  choose k h using hn
  let L : {j // ¬ ok j} → {z // z ∉ Set.range p} :=
    fun j => ⟨g ⟨j.val,k j⟩,h j⟩
  have hl : Function.Injective L := fun i j he => Subtype.ext
    (congrArg Sigma.fst (g.injective (congrArg Subtype.val he)))
  have hc := Fintype.card_le_of_injective L hl
  have hp := Fintype.card_congr (Equiv.ofInjective p p.injective)
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl (fun z => z ∈ Set.range p),
    ← hp,Fintype.card_subtype ok] at hc
  exact ⟨univ.filter ok,hc,fun i hi => (mem_filter.mp hi).2⟩

end
end Profiles

