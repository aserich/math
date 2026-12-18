module
public import Bethe.PairShift

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}
variable {u : Tape} {w : Labels.Ω} {L : Law c W} {r : ℕ}


open OrderBall
namespace Direct

/-- The two branches are read using the actual neighbors. An address
is the sequence of successive vertex numbers. A tag at one endpoint
uses the same pair of iid labels as at the other. -/
def branch (a : Net c W) (u : Tape) (i j : ℕ) : Branch :=
  let rec go (x y : ℕ) : Branch
    | [] => (a.b x,(a.near x).erase y,fun t => (a.w x t,u (key x t)))
    | k::l => go k x l
  go i j

def view (a : Net c W) (u : Tape) (i j : ℕ) : Input :=
  ((a.w i j,u (key i j)),branch a u i j,branch a u j i)

theorem shift (a : Net c W) (u : Tape) (i j k : ℕ) :
    next (branch a u i j) k = branch a u k i := by
  funext l
  rfl

theorem mbranch (i j : ℕ) :
    Measurable (fun x : Net c W × Tape => branch x.1 x.2 i j) := by
  apply Measurable.of_eval
  intro l
  induction l generalizing i j with
  | nil =>
    exact ((mb i).comp measurable_fst).prodMk
      ((meas_discrete (fun s : Finset ℕ => s.erase j) ((mnear i).comp measurable_fst)).prodMk
        (Measurable.of_eval fun k => ((mw i k).comp measurable_fst).prodMk
          ((measurable_pi_apply (key i k)).comp measurable_snd)))
  | cons k l ih => exact ih k i

theorem mview (i j : ℕ) : Measurable (fun x : Net c W × Tape => view x.1 x.2 i j) :=
  (((mw i j).comp measurable_fst).prodMk ((measurable_pi_apply (key i j)).comp measurable_snd)).prodMk
    ((mbranch i j).prodMk (mbranch j i))

theorem reflex (τ : ℝ) (r : ℕ) (A : Branch) : Match τ r A A := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih =>
    rw [Match]
    exact ⟨rfl,Equiv.refl _,fun _ => ⟨⟨rfl,rfl,fun _ => rfl⟩,ih _⟩⟩

def probability (R : Rule r) (a : Net c W) (u : Tape) (i j : ℕ) :=
  R.p (view a u i j)

variable (R : Rule r)

theorem prob_flip (hj : j ∈ a.near i) : probability R a u i j = probability R a u j i := by
  refine R.invariant (x:=view a u i j) (y:=view a u j i) ⟨?_,Or.inr ⟨reflex ..,reflex ..⟩⟩
  exact ⟨a.flip _ _ hj,congrArg (fun t => (u t).1) (key_symm _ _),
    fun _ => congrArg (fun t => (u t).2) (key_symm _ _)⟩

theorem mprob (i j : ℕ) :
    Measurable (fun x : Net c W × Tape => probability R x.1 x.2 i j) :=
  R.measurable.comp (mview i j)

theorem prob_unit (a : Net c W) (u : Tape) (i j : ℕ) :
    UnitProb (probability R a u i j) := R.range _

theorem prob_zero (a : Net c W) (u : Tape) (i j : ℕ) (he : a.w i j = 0) :
    probability R a u i j = 0 := R.zero _ he

def kept (a : Net c W) (u : Tape) (i j : ℕ) :=
  (u (key i j)).2 ≤ probability R a u i j

theorem kept_flip (hj : j ∈ a.near i) : kept R a u i j ↔ kept R a u j i := by
  rw [kept,kept,prob_flip R hj,key_symm]

def pruned (a : Net c W) (u : Tape) (i : ℕ) :=
  (a.near i).filter (kept R a u i)

def pass (a : Net c W) (u : Tape) (i : ℕ) : List ℕ → Prop
  | [] => True
  | j::l => kept R a u i j ∧ pass a u j l

theorem reduced :
    Reduced (pruned R a u) i d l ↔ Reduced a.near i d l ∧ pass R a u i l := by
  induction l generalizing i d with
  | nil => simp [Reduced,pass]
  | cons j l ih =>
    rw [Reduced,Reduced,pass,pruned,mem_filter,ih]
    tauto

def openGraph (a : Net c W) (u : Tape) : Net c W :=
  {a with
    near := pruned R a u
    sym := fun _ _ hj => mem_filter.mpr
      ⟨a.sym _ _ (mem_filter.mp hj).1,(kept_flip R (mem_filter.mp hj).1).mp (mem_filter.mp hj).2⟩
    forest := fun i l m hl hm => a.forest i l m ((reduced R).mp hl).1 ((reduced R).mp hm).1
    flip := fun _ _ h => a.flip _ _ (mem_filter.mp h).1 }

theorem adj : j ∈ (openGraph R a u).near i ↔ j ∈ a.near i ∧ kept R a u i j :=
  mem_filter

theorem mopen : Measurable (fun x : Net c W × Tape => openGraph R x.1 x.2) := by
  apply Net.measurable
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (marr.comp measurable_fst).snd
  apply meas_filter ((mnear i).comp measurable_fst)
  intro j
  exact measurableSet_le (((measurable_pi_apply (key i j)).comp measurable_snd).snd) (mprob R i j)

end Direct
end
end Bethe.Net.Bond
