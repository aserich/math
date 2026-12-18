module
public import Bethe.GWTree

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {W c : ℝ} {D : Data W} (B : Branch D)

abbrev Bundle := B.H × Mark W × B.H
abbrev joint : Measure B.Bundle := B.ν.prod (D.weights.prod B.ν)
def mark (z : B.Bundle) (t : ℝ) : B.Link := (z.1,(z.2.1,t),z.2.2)

theorem marked : MeasurePreserving (fun z : B.Bundle × ℝ => B.mark z.1 z.2)
    (B.joint.prod unitLaw) B.edges :=
  ((MeasurePreserving.id B.ν).prod (((measurePreserving_prodAssoc D.weights unitLaw B.ν).symm _).comp
    (((MeasurePreserving.id D.weights).prod (swapped B.ν unitLaw)).comp
      (measurePreserving_prodAssoc D.weights B.ν unitLaw)))).comp
    (measurePreserving_prodAssoc B.ν (D.weights.prod B.ν) unitLaw)

theorem attach_ae {p : B.Link → Prop} (hp : MeasurableSet {a | p a})
    (h : ∀ᵐ z ∂B.joint, ∀ᵐ t ∂unitLaw, p (B.mark z t)) : ∀ᵐ a ∂B.edges, p a := by
  rw [← B.marked.map_eq,ae_map_iff B.marked.measurable.aemeasurable hp]
  exact (Measure.ae_prod_iff_ae_ae (hp.preimage B.marked.measurable)).mpr h

def descend : List ℕ → B.H → B.H
  | [] => id
  | i::l => fun h => descend l (B.limbs h i).2

theorem mdescend (l : List ℕ) : Measurable (B.descend l) := by
  induction l with
  | nil => exact measurable_id
  | cons i l ih => exact ih.comp (B.mlimb i).snd

theorem distinct (l : List ℕ) (j : ℕ) :
    ∀ᵐ a ∂B.edges, a.2.1.2 ≠ (B.limbs (B.descend l a.1) j).1.2 := by
  refine B.attach_ae (measurableSet_eq_fun measurable_snd.fst.snd
    ((B.mlimb j).comp ((B.mdescend l).comp measurable_fst)).fst.snd).compl ?_
  exact Eventually.of_forall fun z => measure_eq_zero_iff_ae_notMem.mp (measure_singleton
    (μ:=unitLaw) (B.limbs (B.descend l z.1) j).1.2)

theorem positive :
    ∀ᵐ a ∂B.edges, 0 < a.2.1.2 := by
  apply B.attach_ae (measurableSet_lt measurable_const measurable_snd.fst.snd)
  refine Eventually.of_forall fun z => ?_
  filter_upwards [unit_ae,measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ:=unitLaw) 0)]
    with t ht he
  exact lt_of_le_of_ne ht.1 (Ne.symm he)

variable [D.Positive]

theorem points_inside (r : ℕ) (h : B.H) (e : Bond W) (g : B.H) {t : ℝ}
    (ht : t ∈ B.clock.others r (B.attach h e g) (B.port h)) :
    ∃ (l : List ℕ) (j : ℕ), t = (B.limbs (B.descend l h) j).1.2 := by
  induction r generalizing h e g with
  | zero =>
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact False.elim (notMem_empty t hi)
  | succ r ih =>
    obtain ⟨i,h₁,h₂⟩ := mem_biUnion.mp ht
    let j := index (B.port h) i
    have hu : (B.attach h e g).2 i = B.limbs h j :=
      (congrArg (B.attach h e g).2 (skip_index (mem_erase.mp h₁).1).symm).trans (B.at_skip ..)
    rw [Tree.Timing.marks] at h₂
    rcases mem_insert.mp h₂ with he | he
    · exact ⟨[],j,he.trans (congrArg (fun z : B.Arm => z.1.2) hu)⟩
    change t ∈ B.clock.others r (B.move (B.attach h e g) i) (B.back (B.attach h e g) i) at he
    rw [move,back,hu] at he
    obtain ⟨l,k,hk⟩ := ih _ _ _ he
    exact ⟨j::l,k,hk⟩

theorem regular : B.clock.Regular := by
  constructor
  · exact (B.to_vertices B.positive).mono fun _ hv i hi => hv i hi
  intro r
  have he := B.to_vertices (ae_all_iff.mpr fun l => ae_all_iff.mpr (B.distinct l))
  filter_upwards [he] with v hv i hi h
  have hk : B.clock.stamp v i ∈ B.clock.others r (B.attach (B.own v i) (v.2 i).1 (v.2 i).2)
      (B.port (B.own v i)) := by
    erw [B.attach_own (mem_range.mp hi),port_own]
    exact h
  obtain ⟨l,j,hj⟩ := B.points_inside _ _ _ _ hk
  exact hv i hi l j hj

end
end Bethe.GW.Branch
