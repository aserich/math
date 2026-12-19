-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Point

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


def routed (d : Draw κ N p) (j : Site N) : Prop := j = d.site ∧ d.lit

instance routed_decidable (d : Draw κ N p) (j : Site N) : Decidable (routed d j) :=
  by unfold routed; infer_instance

def sendTo (d : Draw κ N p) (j : Site N) (v : control L p) (xs : List (Message κ L p)) :=
  if routed d j then (v,d.sign)::xs else xs

def messages (z : Supply κ N b p) (j : Site N) : Pathway L N b p → List (Message κ L p)
  | [] => []
  | (i,v)::xs => sendTo (fetch z i) j v (messages z j xs)

def whole (F : Table κ p) (z : Supply κ N b p) : Strip L N → Pathway L N b p → Strip L N
  | U, [] => U
  | U, (i,v)::xs => whole F z (extend U (fetch z i) F v) xs

omit [Fintype κ] [Nonempty κ] in
lemma Packs.through {S : State κ L N b p} {z : Supply κ N b p} {U : Strip L N}
    (h : Packs S z U) (F : Table κ p) (xs : Pathway L N b p) :
    Packs (play F S xs) z (whole F z U xs) := by
  induction xs generalizing S U with
  | nil => exact h
  | cons a xs ih => exact ih (h.step a.1 F a.2)

omit [Fintype κ] [Nonempty κ] in
lemma host_on (U : Strip L N) (d : Draw κ N p) (F : Table κ p) (v : control L p)
    (j : Site N) (h : routed d j) :
    goesTo (atSite (extend U d F v) j) (feed (atSite U j) F (v,d.sign)) := by
  refine ⟨id,KernelTower.Projects.refl _ _,fun w => ?_⟩
  erw [pathMap_id]
  refine ⟨rfl,?_⟩
  dsimp only [atSite,extend,feed,hostCost]
  rw [ite_eq_left h.1,ite_eq_left h.2]

omit [Fintype κ] [Nonempty κ] in
lemma host_off (U : Strip L N) (d : Draw κ N p) (F : Table κ p) (v : control L p)
    (j : Site N) (h : ¬ routed d j) :
    goesTo (atSite (extend U d F v) j) (atSite U j) := by
  refine ⟨Prod.fst,projects_first _ U.T (hidden v),fun w => ?_⟩
  erw [pathMap_fst]
  refine ⟨rfl,?_⟩
  dsimp only [atSite,extend,hostCost]
  unfold routed at h
  split_ifs <;> first | simp only [add_zero] | tauto

omit [Fintype κ] [Nonempty κ] in
lemma at_site_eq (F : Table κ p) (z : Supply κ N b p) (U : Strip L N)
    (xs : Pathway L N b p) (j : Site N) :
    value (atSite (whole F z U xs) j) = value (stack F (atSite U j) (messages z j xs)) := by
  induction xs generalizing U with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨i,v⟩ := a
    rw [whole,ih,messages,sendTo]
    split_ifs with h
    · exact ((host_on U _ F v j h).stack_same F _).same
    · exact ((host_off U _ F v j h).stack_same F _).same

omit [Fintype κ] [Nonempty κ] in
lemma full_split (F : Table κ p) (z : Supply κ N b p) (xs : Pathway L N b p) :
    backwardLog _ (play F (bare L N b p) xs).T (gridExponents L) ((play F (bare L N b p) xs).H z) =
    ∑ j : Site N, star F (messages z j xs) := by
  rw [((empty_pack (L := L) z).through F xs).split]
  apply Finset.sum_congr rfl
  intro j _
  exact at_site_eq F z (emptyStrip L N) xs j

lemma split_plain (R : Rate p) (F : Table κ p) (xs : Pathway L N b p) :
    plain ((play F (bare L N b p) xs).frame R) =
    ∑ j : Site N, (iid N b (drawLaw R N)).expect (fun z => star F (messages z j xs)) := by
  rw [← FiniteLaw.expect_fintype_sum]
  exact FiniteLaw.expect_congr _ fun z => full_split F z xs

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
