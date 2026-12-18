module
public import Bethe.OrderMask

@[expose] public section
namespace Bethe.OrderBall.Record
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {W τ : ℝ} {x y : Input} {u v : Mark} {A B : Branch} {r : ℕ}


abbrev Ball (W : ℝ) (r : ℕ) := ↥(Set.range (observe W r))

def read (W : ℝ) (r : ℕ) (x : Input) : Ball W r := ⟨_,x,rfl⟩

theorem mread (W : ℝ) (r : ℕ) : Measurable (read W r) := (mobserve W r).subtype_mk

theorem box_bound (hw : 0 ≤ W) (x : ℝ) : box W x ∈ Set.Icc 0 W :=
  ⟨le_max_left _ _,max_le hw (min_le_left _ _)⟩

theorem valid_shown (hw : 0 ≤ W) (u : Mark) : ValidMark W (showMark W τ u) := by
  refine ⟨box_bound hw _,box_bound zero_le_one _,?_⟩
  simp only [showMark]
  split
  · exact box_bound zero_le_one _
  exact ⟨le_rfl,zero_le_one⟩

theorem valid_keep (hw : 0 ≤ W) (A : Branch) : Valid W (keep W τ r A) := by
  have hb : ValidMark W blank := ⟨⟨le_rfl,hw⟩,⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  induction r generalizing A with
  | zero =>
    rintro (_|⟨i,l⟩)
    · refine ⟨box_bound hw _,fun j => ?_⟩;simp only [keep,node,notMem_empty,ite_false];exact hb
    simp only [keep,node,notMem_empty,ite_false]
    exact ⟨⟨le_rfl,hw⟩,fun _ => hb⟩
  | succ r ih =>
    rintro (_|⟨i,l⟩)
    · refine ⟨box_bound hw _,fun j => ?_⟩
      simp only [keep,node,Function.comp_apply]
      split
      · exact valid_shown hw _
      exact hb
    simp only [keep,node]
    split
    · exact ih _ _
    exact ⟨⟨le_rfl,hw⟩,fun _ => hb⟩

theorem valid_ball (hw : 0 ≤ W) (z : Ball W r) :
    ValidMark W z.val.1 ∧ z.val.1.2.2 = 0 ∧ Valid W z.val.2.1 ∧ Valid W z.val.2.2 := by
  obtain ⟨_,x,rfl⟩ := z
  exact ⟨valid_shown hw _,private_hidden ..,valid_keep hw _,valid_keep hw _⟩

/-- A Borel function on finite observations with values in [0,1].
The only freedom in the observation is the choice of incidence names
and of the order of the two ends of the central edge. -/
structure Policy (W : ℝ) (r : ℕ) where
  p : Ball W r → Set.Icc (0:ℝ) 1
  measurable : Measurable p
  invariant : ∀ {s t : Ball W r}, Same r s.val t.val → p s = p t
  zero : ∀ s, s.val.1.1 = 0 → (p s).val = 0

def Policy.extend (P : Policy W r) : Rule r where
  p x := (P.p (read W r x)).val
  measurable := measurable_subtype_coe.comp (P.measurable.comp (mread W r))
  invariant {x y} h := congrArg Subtype.val
    (P.invariant (s:=read W r x) (t:=read W r y) (observe_same W h))
  range x := (P.p _).property
  zero x hx := by
    refine P.zero _ ?_
    change box W x.1.1 = 0
    rw [hx,box,max_eq_left (min_le_right _ _)]

def restrict (W : ℝ) (Q : Rule r) : Policy W r where
  p s := ⟨_,Q.range s.val⟩
  measurable := (Q.measurable.comp measurable_subtype_coe).subtype_mk
  invariant h := Subtype.ext (Q.invariant h)
  zero s := Q.zero s.val

theorem recover (P : Policy W r) (hw : 0 ≤ W) (s : Ball W r) :
    (restrict W P.extend).p s = P.p s := by
  obtain ⟨hu,_,ha,hb⟩ := valid_ball hw s
  exact (P.invariant (s:=s) (t:=read W r s.val) (observed hu ha hb r)).symm

theorem read_value (Q : Rule r) (h : ValidMark W x.1) (ha : Valid W x.2.1) (hb : Valid W x.2.2) :
    (restrict W Q).extend.p x = Q.p x := (Q.invariant (observed h ha hb r)).symm

end
end Bethe.OrderBall.Record
