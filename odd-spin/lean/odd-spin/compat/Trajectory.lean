-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Equip

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]

variable {p b L N : ℕ}


abbrev Pathway (L N b p : ℕ) := List (Cell N b × control L p)

/-- A finite schedule visits each remaining slot once, in any order. -/
inductive Fits : Finset (Cell N b) → Pathway L N b p → Prop
  | nil : Fits ∅ []
  | cons {i W v tail} : i ∉ W → Fits W tail → Fits (insert i W) ((i,v)::tail)

def play (F : Table κ p) : State κ L N b p → Pathway L N b p → State κ L N b p
  | S, [] => S
  | S, (i,v)::xs => play F (receive S i F v) xs

def charge (F : Table κ p) (q : Hierarchy (L+1)) (xs : Pathway L N b p) :=
  (xs.map (fun x => field F q x.2)).sum

lemma Fits.length {W : Finset (Cell N b)} {xs : Pathway L N b p} (h : Fits W xs) :
    xs.length = W.card := by
  induction h with
  | nil => simp
  | cons hi _ ih => simp [hi,ih]

lemma Fits.nodup {W : Finset (Cell N b)} {xs : Pathway L N b p} (h : Fits W xs) :
    (xs.map Prod.fst).Nodup ∧ (xs.map Prod.fst).toFinset = W := by
  induction h with
  | nil => simp
  | @cons i W v tail hi _ ih =>
    have hh : i ∉ tail.map Prod.fst := by simpa [← ih.2] using hi
    simp [hh,ih.1,ih.2]

theorem replace_all (R : Rate p) (F : Table κ p) {B ε : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (hn : 0 < N)
    (h : MoveProperty L N (2*B*b) (2*B) F ε) (q : Hierarchy (L+1))
    (W : Finset (Cell N b)) (S : State κ L N b p) (hS : Loose S W B) :
    ∃ xs, Fits W xs ∧
      optimum ((equip S W F).frame R) - W.card * (R.r*edge F q) ≤
      optimum ((play F S xs).frame R) - R.u * charge F q xs + W.card * (R.r*ε) := by
  induction W using Finset.induction_on generalizing S with
  | empty => exact ⟨[],Fits.nil,by simp [play,charge,equip_empty]⟩
  | @insert i W hi ih =>
    have hv := equip_vacant hi (hS.1 i (Finset.mem_insert_self i W)) F
    have hc := reservoir_stable hi hS R F hb hf
    obtain ⟨v,hv'⟩ := replace_one _ R i hv F hb hf hc hn h q
    obtain ⟨tail,ht,ht'⟩ := ih _ (Loose.receive hi hS F v hb hf)
    refine ⟨(i,v)::tail,.cons hi ht,?_⟩
    rw [equip_attach _ hi,equip_receive] at hv'
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,play]
    have he : charge F q ((i,v)::tail) = field F q v + charge F q tail := by
      simp [charge]
    rw [he]
    linarith

#print axioms replace_all

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
