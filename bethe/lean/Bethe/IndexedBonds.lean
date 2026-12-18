module
public import Bethe.SilentLaw

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}


/-- Product-uniform labels indexed directly by unordered vertex
pairs. Only the min-max coordinates of real edges are used. -/
abbrev Tape := (ℕ × ℕ) → Labels.Pair
abbrev random : Measure Tape := Measure.infinitePi (fun _ => Labels.labelLaw)
def key (i j : ℕ) := (min i j,max i j)

theorem key_symm (i j : ℕ) : key i j = key j i := Prod.ext (min_comm _ _) (max_comm _ _)
theorem key_equal : key i j = key k p ↔ (i=k ∧ j=p) ∨ (i=p ∧ j=k) := by
  simp only [key,Prod.mk.injEq]
  omega

variable {u : Tape}

def Live (a : Net c W) (u : Tape) (i j : ℕ) :=
  (u (key i j)).2 ≤ a.w i j / (1+c + a.w i j)

theorem live_symm (hj : j ∈ a.near i) : Live a u i j ↔ Live a u j i := by
  unfold Live
  rw [key_symm,a.flip i j hj]

def retained (a : Net c W) (u : Tape) (i : ℕ) := (a.near i).filter (Live a u i)

def pass (a : Net c W) (u : Tape) (i : ℕ) : List ℕ → Prop
  | [] => True
  | j::l => Live a u i j ∧ pass a u j l

theorem pass_last (a : Net c W) (u : Tape) (i j : ℕ) (l : List ℕ) :
    pass a u i (l++[j]) ↔ pass a u i l ∧ Live a u (l.getLastD i) j := by
  induction l generalizing i with
  | nil => simp [pass]
  | cons k l ih => rw [List.cons_append,pass,ih,pass,List.getLastD_cons,and_assoc]

theorem reduced :
    Reduced (retained a u) i d l ↔ Reduced a.near i d l ∧ pass a u i l := by
  induction l generalizing i d with
  | nil => simp [Reduced,pass]
  | cons j l ih =>
    rw [Reduced,Reduced,pass,retained,mem_filter,ih]
    tauto

def trim (a : Net c W) (u : Tape) : Net c W :=
  {a with
    near := retained a u
    sym := fun _ _ hj => mem_filter.mpr
      ⟨a.sym _ _ (mem_filter.mp hj).1,(live_symm (mem_filter.mp hj).1).mp (mem_filter.mp hj).2⟩
    forest := fun i l m hl hm => a.forest i l m (reduced.mp hl).1 (reduced.mp hm).1
    flip := fun _ _ h => a.flip _ _ (mem_filter.mp h).1 }

theorem adj : j ∈ (trim a u).near i ↔ j ∈ a.near i ∧ Live a u i j :=
  mem_filter

theorem mtrim : Measurable (fun x : Net c W × Tape => trim x.1 x.2) := by
  apply Net.measurable
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (marr.comp measurable_fst).snd
  apply meas_filter ((mnear i).comp measurable_fst)
  intro j
  have hw : Measurable (fun x : Net c W × Tape => x.1.w i j) := (mw i j).comp measurable_fst
  exact measurableSet_le (((measurable_pi_apply (key i j)).comp measurable_snd).snd)
    (hw.div (measurable_const.add hw))

theorem open_probability (a : Net c W) (hc : 0 < c) (hj : j ∈ a.near i) :
    random.real {u | j ∈ (trim a u).near i} = a.w i j / (1+c+a.w i j) := by
  have hm : MeasurePreserving (fun u : Tape => (u (key i j)).2) random Labels.unitLaw :=
    measurePreserving_snd.comp (measurePreserving_eval_infinitePi _ _)
  have he : {u | j ∈ (trim a u).near i} =
      (fun u : Tape => (u (key i j)).2) ⁻¹' Set.Iic (theta c (a.w i j)) :=
    Set.ext fun _ => adj.trans (and_iff_right hj)
  rw [he,hm.measureReal_preimage measurableSet_Iic.nullMeasurableSet,
    Labels.cdf (theta_unit hc (a.hw _ _).1)]
  rfl

end
end Bethe.Net.Bond
