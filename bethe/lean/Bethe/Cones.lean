module
public import Bethe.Seeds
public import Bethe.Depth

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels Address
variable (T : Tree) {c : ℝ} (hc : 0 < c)

def cone (i : ℕ) : Set Address := {p | ∃ a s, p = a::s ∧ a.1 = i}
def away (i : ℕ) : Set Address := {p | ∃ a s, p = a::s ∧ a.1 ≠ i}

theorem cone_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (cone i) (cone j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,s,rfl,rfl⟩ ⟨b,t,he,rfl⟩
  exact h (congrArg Prod.fst (List.cons.inj he).1)

def child (v : T.V) (j : ℕ) (E : Set Ω) : Set Ω :=
  shift (T.letter v j) ⁻¹' E

def arm (v : T.V) (j : ℕ) (E : Set Ω) : Set Ω :=
  {z | (T.percolate hc).kept (v,z) j} ∩ T.child v j E

theorem child_reads (v : T.V) (j : ℕ) {E : Set Ω} (h : Reads (away (T.back v j)) E) :
    Reads (cone j \ {[T.letter v j]}) (T.child v j E) := by
  refine ⟨h.meas.preimage (shift_preserves labelLaw _).measurable,?_⟩
  intro u z he
  apply h.only
  rintro _ ⟨a,s,rfl,ha⟩
  have hn : a ≠ (T.letter v j).swap := fun e => ha (congrArg Prod.fst e)
  simp only [shift,Function.comp_apply,jump_forward hn]
  exact he ⟨⟨_,_,rfl,rfl⟩,by simp⟩

theorem toss_reads (v : T.V) (j : ℕ) :
    Reads {[T.letter v j]} {z | (T.percolate hc).kept (v,z) j} := by
  refine ⟨((T.percolate hc).mkept j).preimage (measurable_const.prodMk measurable_id),?_⟩
  intro u z he
  change (u [T.letter v j]).2 ≤ _ ↔ (z [T.letter v j]).2 ≤ _
  rw [he (show [T.letter v j] ∈ ({[T.letter v j]} : Set Address) from rfl)]; rfl

theorem arm_reads (v : T.V) (j : ℕ) {E : Set Ω} (h : Reads (away (T.back v j)) E) :
    Reads (cone j) (T.arm hc v j E) :=
  ((T.toss_reads hc v j).inter (T.child_reads v j h)).mono
    (Set.union_subset (Set.singleton_subset_iff.mpr ⟨_,_,rfl,rfl⟩) Set.sdiff_subset)

theorem arm_prob (v : T.V) (j : ℕ) {E : Set Ω} (h : Reads (away (T.back v j)) E) :
    law.real (T.arm hc v j E) = theta c (T.w v j) * law.real E := by
  rw [arm,(T.toss_reads hc v j).mul labelLaw (T.child_reads v j h)
    (Set.disjoint_left.mpr fun _ e g => g.2 e),T.kept_prob hc v j]
  exact congrArg _ ((shift_preserves labelLaw _).measureReal_preimage h.meas.nullMeasurableSet)

def tailEvent (n : ℕ) (v : T.V) (i : ℕ) : Set Ω := {z | (T.bonds hc).reach n (v,z) i}
def forever (v : T.V) (i : ℕ) : Set Ω := {z | (T.bonds hc).side (v,z) i = ∞}

theorem tail_step (n : ℕ) (v : T.V) (i : ℕ) (z : Ω) :
    z ∈ T.tailEvent hc (n+1) v i ↔
      ∃ j ∈ (T.ports v).erase i, z ∈ T.arm hc v j (T.flip (T.tailEvent hc n) v j) := by
  change (∃ j ∈ ((T.percolate hc).opened.ports (v,z)).erase i, _) ↔ _
  simp only [mem_erase,Decision.mem,arm,Set.mem_inter_iff,Set.mem_ofPred,child,Set.mem_preimage]
  apply exists_congr
  intro j
  simp only [and_assoc];rfl

theorem forever_step (v : T.V) (i : ℕ) (z : Ω) :
    z ∈ T.forever hc v i ↔
      ∃ j ∈ (T.ports v).erase i, z ∈ T.arm hc v j (T.flip (T.forever hc) v j) := by
  change (T.bonds hc).side (v,z) i = ∞ ↔ _
  refine ((T.bonds hc).other_ray (v:=(v,z)) (i:=i)).trans ?_
  simp only [rays,mem_filter,mem_erase,bonds,Decision.mem,arm,Set.mem_inter_iff,
    Set.mem_ofPred,child,Set.mem_preimage]
  apply exists_congr
  intro j
  rw [and_comm];simp only [and_assoc];rfl

theorem tail_reads (n : ℕ) (v : T.V) (i : ℕ) : Reads (away i) (T.tailEvent hc n v i) := by
  refine ⟨(measurableSet_setOfPred.mpr ((T.bonds hc).reach_meas n i)).preimage
    (measurable_const.prodMk measurable_id),?_⟩
  induction n generalizing v i with
  | zero => exact fun _ => Iff.rfl
  | succ n ih =>
    intro x y he
    rw [T.tail_step,T.tail_step]
    apply exists_congr
    intro j
    refine and_congr_right fun hj => ?_
    have hr : Reads (away (T.back v j)) (T.flip (T.tailEvent hc n) v j) :=
      ⟨(measurableSet_setOfPred.mpr ((T.bonds hc).reach_meas n _)).preimage
        (measurable_const.prodMk measurable_id),ih _ _⟩
    apply (T.arm_reads hc v j hr).only
    apply he.mono
    rintro _ ⟨a,s,rfl,ha⟩
    exact ⟨a,s,rfl,ha ▸ (mem_erase.mp hj).1⟩

theorem forever_reads (v : T.V) (i : ℕ) : Reads (away i) (T.forever hc v i) := by
  refine ⟨(measurableSet_eq_fun ((T.bonds hc).mside i) measurable_const).preimage
    (measurable_const.prodMk measurable_id),?_⟩
  intro x y he
  exact ((T.bonds hc).all_reach (v,x) i).symm.trans
    ((forall_congr' fun n => (T.tail_reads hc n v i).only he).trans
      ((T.bonds hc).all_reach (v,y) i))

end
end Bethe.Tree
