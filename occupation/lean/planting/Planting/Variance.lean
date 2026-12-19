module
public import Planting.Typical

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

variable {r s r' s' n m d k h : ℕ}

/-- The factor left after excluding cycles up to length h. -/
def ratioConstant (d k h : ℕ) :=
  √(((k:ℝ)-1)/(k-d:ℝ)) *
    exp (-(∑ j ∈ range h, (((d:ℝ)-1)/(k-1:ℝ))^(j+1) / (2*((j:ℝ)+1))))

theorem second_formula (P : Params r s d) (h : ℕ) :
    secondLimit r s d / budget d (r+s) h = ratioConstant d (r+s) h := by
  let k := r+s
  have he : activity d k 1 h (sqSignal k) =
      ∑ j ∈ range h, (((d:ℝ)-1)/(k-1:ℝ))^(j+1) / (2*((j:ℝ)+1)) := by
    refine sum_congr rfl fun j _ => ?_
    rw [intensity_sq P.hk d (j+1),Nat.cast_add j 1,Nat.cast_one]
    simp only [k,div_eq_mul_inv,mul_inv_rev]
    ring
  change _ / exp (activity d k 1 h (sqSignal k)) = ratioConstant d k h
  rw [ratioConstant,exp_neg,← he,div_eq_mul_inv]
  simp only [k,secondLimit,Nat.cast_add]

end
end Occupy.Statement
