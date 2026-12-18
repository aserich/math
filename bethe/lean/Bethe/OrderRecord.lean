module
public import Bethe.OrderBall

@[expose] public section
namespace Bethe.OrderBall.Record
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {W τ : ℝ} {x y : Input} {u v : Mark} {A B : Branch} {r : ℕ}


/-! Present a finite edge ball with bounded marks. Delete all data
outside the ball, including every random toss that is not strictly
earlier. Branches are stored by finite addresses with zero padding. -/

def box (W x : ℝ) := max 0 (min W x)
def blank : Mark := (0,0,0)
def empty : Branch := fun _ => (0,∅,fun _ => blank)

def showMark (W τ : ℝ) (u : Mark) : Mark :=
  (box W u.1, box 1 u.2.1, if box 1 u.2.1 < box 1 τ then box 1 u.2.2 else 0)

def node (b : ℝ) (S : Finset ℕ) (u : ℕ → Mark) (f : ℕ → Branch) : Branch
  | [] => (b,S,fun i => if i ∈ S then u i else blank)
  | i::l => if i ∈ S then f i l else empty l

theorem descend (b : ℝ) {S : Finset ℕ} (u : ℕ → Mark) (f : ℕ → Branch)
    {i : ℕ} (hi : i ∈ S) : next (node b S u f) i = f i := by
  funext l;exact ite_eq_left hi

theorem mark (b : ℝ) {S : Finset ℕ} (u : ℕ → Mark) (f : ℕ → Branch)
    {i : ℕ} (hi : i ∈ S) : bond (node b S u f) i = u i := ite_eq_left hi

def keep (W τ : ℝ) : ℕ → Branch → Branch
  | 0,A => node (box W (field A)) ∅ (fun _ => blank) (fun _ => empty)
  | r+1,A => node (box W (field A)) (sons A) (showMark W τ ∘ bond A)
      (fun i => keep W τ r (next A i))

def observe (W : ℝ) (r : ℕ) (x : Input) : Input :=
  (showMark W x.1.2.1 x.1, keep W x.1.2.1 r x.2.1, keep W x.1.2.1 r x.2.2)

theorem private_hidden (W : ℝ) (r : ℕ) (x : Input) : (observe W r x).1.2.2 = 0 :=
  ite_eq_right (lt_irrefl _)

theorem kept_finite (W τ : ℝ) (r : ℕ) (A : Branch) :
    ∃ S : Finset (List ℕ), ∀ l ∉ S, keep W τ r A l = empty l := by
  induction r generalizing A with
  | zero =>
    refine ⟨{[]},?_⟩
    rintro (_|⟨i,l⟩) hl
    · simp at hl
    simp [keep,node,empty]
  | succ r ih =>
    choose V hv using fun i => ih (next A i)
    refine ⟨insert [] ((sons A).biUnion fun i => (V i).image (List.cons i)),?_⟩
    rintro (_|⟨i,l⟩) hl
    · simp at hl
    rw [keep,node]
    split
    next hi =>
      refine hv _ _ (fun h => hl ?_)
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ h⟩)
    rfl

theorem mkeep (W : ℝ) (r : ℕ) :
    Measurable (fun z : ℝ × Branch => keep W z.1 r z.2) := by
  induction r with
  | zero =>
    apply Measurable.of_eval
    rintro (_|⟨i,l⟩)
    · simp only [keep,node,field,box];fun_prop
    simp only [keep,node];exact measurable_const
  | succ r ih =>
    apply Measurable.of_eval
    have hm : Measurable (fun z : ℝ × Branch => sons z.2) :=
      ((measurable_pi_apply []).comp measurable_snd).snd.fst
    have hs (i : ℕ) : MeasurableSet {z : ℝ × Branch | i ∈ sons z.2} :=
      hm ((Set.to_countable {s | i ∈ s}).measurableSet)
    rintro (_|⟨i,l⟩)
    · simp only [keep,node]
      refine Measurable.prodMk (by unfold field box;fun_prop) (hm.prodMk (Measurable.of_eval fun j => ?_))
      refine Measurable.ite (hs j) ?_ measurable_const
      simp only [Function.comp_apply,showMark,box,bond]
      refine Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop) ?_)
      exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
    simp only [keep,node]
    refine Measurable.ite (hs i) ?_ measurable_const
    have ht : Measurable (fun z : ℝ × Branch => next z.2 i) :=
      Measurable.of_eval fun k => (measurable_pi_apply (i::k)).comp measurable_snd
    exact (measurable_pi_apply l).comp (ih.comp (measurable_fst.prodMk ht))

theorem mobserve (W : ℝ) (r : ℕ) : Measurable (observe W r) := by
  refine Measurable.prodMk ?_ (((mkeep W r).comp
    (measurable_fst.snd.fst.prodMk measurable_snd.fst)).prodMk
    ((mkeep W r).comp (measurable_fst.snd.fst.prodMk measurable_snd.snd)))
  simp only [showMark,lt_self_iff_false,ite_false,box];fun_prop

end
end Bethe.OrderBall.Record
