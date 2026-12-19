module
public import RowLP.Contrast
public import RowLP.Triangles
public import MultiView.ManyShuffle

@[expose] public section
namespace RowLP.Stability
open MultiView.Many
open Finset hiding diag
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-- Simultaneous exchange of the two row labels in all views. -/
def mate (e : Tuple V (Fin 2)) : Tuple V (Fin 2) := fun v => Equiv.swap 0 1 (e v)

theorem binary_exchange (i j : V) {z : Tuple V (Fin 2) → ℝ}
    (hz : Rows z) (f : Fin 2 → Fin 2 → ℝ) :
    ∑ e, z e * f (e i) (e j) = ∑ e, z e * f (mate e i) (mate e j) := by
  let a (x : Fin 2) := f x 0 + f x 1
  let b (y : Fin 2) := f 0 y + f 1 y - a 0 - a 1
  have hf (x y : Fin 2) :
      f x y - f (Equiv.swap 0 1 x) (Equiv.swap 0 1 y) = a x + b y := by
    fin_cases x <;> fin_cases y <;> norm_num [a,b] <;> ring
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  simp only [← mul_sub,mate,hf,mul_add,sum_add_distrib,hz.eval]
  simp only [Fin.sum_univ_two,a,b]
  ring

theorem same_value {z : Tuple V (Fin 2) → ℝ} (hz : Rows z) (w : Tables V (Fin 2)) :
    value (weight w) z = ∑ e, z e * weight w (mate e) := by
  simp only [value,weight,entry,mul_sum]
  rw [sum_comm, sum_comm (s:= (univ : Finset (Tuple V (Fin 2))))]
  exact sum_congr rfl fun p _ => binary_exchange p.val.1 p.val.2 hz (fun i j => w (p,i,j))

def binaryOrder (e : Tuple V (Fin 2)) : Orders V (Fin 2) :=
  fun i => if e i = 0 then Equiv.refl _ else Equiv.swap 0 1

omit [Fintype V] [LinearOrder V] in
theorem binary_pair (e : Tuple V (Fin 2)) :
    reindex (binaryOrder e) (diag 0) = e ∧ reindex (binaryOrder e) (diag 1) = mate e := by
  constructor <;> funext i <;> simp only [reindex,Equiv.coe_fn_mk,binaryOrder,diag,mate] <;>
    generalize e i = x <;> fin_cases x <;> norm_num

/-- For any number of views with two objects, every pair-additive objective
has a common integral maximizer of the row and partition programs. -/
theorem binary_optimal (r : V) (w : Tables V (Fin 2)) :
    ∃ σ : Orders V (Fin 2), Feasible (plan σ (truth r)) ∧
      ∀ z, Rows z → value (weight w) z ≤ value (weight w) (plan σ (truth r)) := by
  obtain ⟨e,_,h⟩ := exists_max_image (univ : Finset (Tuple V (Fin 2)))
    (fun e => weight w e + weight w (mate e)) univ_nonempty
  refine ⟨inverse (binaryOrder e),feasible _ (truth_feasible r),?_⟩
  intro z hz
  have ht := Separation.total hz r
  norm_num at ht
  have hu := sum_le_sum (s:=univ) (fun d hd => mul_le_mul_of_nonneg_left (h d hd) (hz.nonneg d))
  simp only [mul_add,sum_add_distrib,← sum_mul,ht,← same_value hz w] at hu
  rw [← value_inv (binaryOrder e) _ (plan _ _),plan_inverse]
  conv_rhs => rw [value,eval_truth,Fin.sum_univ_two]
  simp only [plan, (binary_pair e).1,(binary_pair e).2]
  unfold value at *
  linarith


end
end RowLP.Stability

