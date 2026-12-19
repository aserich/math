module

public import RowLP.Cuts

@[expose] public section

/-!
Subtract half the energy from every score of its type. This is only
an accounting convention. For a feasible plan all such shifts cancel.
-/

namespace RowLP
open Finset hiding diag
open MultiView.Many
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]
    (a : V) {z : Tuple V I → ℝ}

theorem Rows.eval (hz : Rows z) (f : I → ℝ) :
    ∑ e, z e * f (e a) = ∑ i, f i := by
  calc
    _ = ∑ e, ∑ i, (if e a = i then z e else 0) * f i := by simp [ite_mul]
    _ = ∑ i, (∑ e, if e a = i then z e else 0) * f i := by
      rw [sum_comm]
      simp_rw [sum_mul]
    _ = _ := by simp [hz.rows]

theorem Rows.value_gap (hz : Rows z) (w : Tuple V I → ℝ) :
    value w z - value w (truth a) = ∑ e, z e * (w e - w (diag (e a))) := by
  simp only [value,mul_sub,sum_sub_distrib,eval_truth,
    hz.eval a (fun i => w (diag i))]

def gain (S : Tables V I) (A : Edge V → ℝ) (e : Tuple V I) :=
  crossing e (fun p => S (entry e p) - A p/2)

def due (S : Tables V I) (A : Edge V → ℝ) (i : I) (p : Edge V) :=
  S (p,i,i) - A p/2

theorem collected (g : I → Edge V → ℝ) :
    ∑ i, loss a z i (g i) =
      ∑ e, moved a z e * crossing e (fun p => g (e p.val.1) p) := by
  unfold loss lost crossing
  rw [sum_comm]
  simp only [sum_mul,mul_sum]
  rw [sum_comm (s := (univ : Finset (Tuple V I))) (t := (univ : Finset (Edge V)))]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single_of_mem (e p.val.1) (mem_univ _)]
  · by_cases he : e p.val.1 = e p.val.2
    · simp [he]
    · simp [he,Ne.symm he]
  · intro i _ hi
    simp [Ne.symm hi]

theorem Rows.contrast (hz : Rows z) (S : Tables V I) (A : Edge V → ℝ) :
    value (weight S) z - value (weight S) (truth a) =
      (∑ e, moved a z e * gain S A e) - ∑ i, loss a z i (due S A i) := by
  have truth_sum :
      value (weight S) (truth a) = ∑ e, z e * ∑ p : Edge V, S (p,e p.val.1,e p.val.1) := by
    rw [value,eval_truth]
    simp only [weight,entry,diag,mul_sum]
    rw [sum_comm, sum_comm (s := (univ : Finset (Tuple V I)))]
    exact sum_congr rfl fun p _ => (hz.eval p.val.1 (fun i => S (p,i,i))).symm
  rw [truth_sum,collected a (z := z) (due S A),value,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases he : e = diag (e a)
  · have hall (p : Edge V) : e p.val.1 = e p.val.2 :=
      (congrFun he p.val.1).trans (congrFun he p.val.2).symm
    rw [moved,mistake,ite_eq_left he,mul_zero,zero_mul,zero_mul]
    simp only [weight,entry,hall,sub_self]
  rw [moved,mistake,ite_eq_right he,mul_one,← mul_sub,← mul_sub]
  congr 1
  unfold gain crossing weight
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : e p.val.1 = e p.val.2
  · simp [entry,hp]
  · simp only [ite_eq_left hp,due]
    ring

end
end RowLP
