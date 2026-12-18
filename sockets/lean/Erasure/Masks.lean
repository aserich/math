module
public import Erasure.Fibre

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}

def coin (h : ε ∈ Probability) : Bias :=
  ⟨fun b => if b then ε else 1-ε,
    by rintro (_|_) <;> simp <;> linarith [h.1,h.2],by simp⟩

@[simp] theorem coin1 (h : ε ∈ Probability) : coin h true = ε := rfl
@[simp] theorem coin0 (h : ε ∈ Probability) : coin h false = 1-ε := rfl

def eraseMask (h : ε ∈ Probability) (n d : ℕ) : Selection.Dist (Mask n d) :=
  joint fun _ => coin h

def memory (h : ε ∈ Probability) (x : Words n d) : Selection.Dist (Data n d) :=
  reports (fun _ => bec h) x

theorem report_match (h : ε ∈ Probability) (x : Words n d) (s : Mask n d) :
    memory h x (received x s) = eraseMask h n d s := by
  simp only [memory,reports,rowLaw,joint_apply,eraseMask,Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  cases hs : s (i,j) <;> simp [received,hs,bec_eval]

theorem report_zero (h : ε ∈ Probability) (x : Words n d) (o : Data n d)
    (hu : received x (erased o) ≠ o) : memory h x o = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  simp only [memory,reports,rowLaw,joint_apply]
  apply prod_eq_zero (mem_univ i)
  apply prod_eq_zero (mem_univ j)
  cases hv : o i j with
  | none => simp [received,erased,hv] at hj
  | some t =>
    have he : x i j ≠ t := by simpa [received,erased,hv] using hj
    simp [bec_eval,Ne.symm he]

theorem mask_expect (h : ε ∈ Probability) (x : Words n d) (f : Data n d → ℝ) :
    (memory h x).E f = (eraseMask h n d).E (fun s => f (received x s)) := by
  classical
  have he (o : Data n d) : memory h x o =
      ∑ s : Mask n d, if received x s = o then eraseMask h n d s else 0 := by
    rw [sum_eq_single (erased o)]
    · split
      · next hg => exact (congrArg (memory h x) hg.symm).trans (report_match _ _ _)
      · next hg => exact report_zero _ _ _ hg
    · intro s _ hs
      exact ite_eq_right fun ht => hs ((erased_received _ _).symm.trans (congrArg erased ht))
    simp
  simp only [Selection.Dist.E,he,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp


end
end OnePool.Erasure
