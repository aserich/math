module
public import Occupy.Moments
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

abbrev Word (r m : ℕ) := Fin m → Fin (r+1)
def count (f : Word r m) := ∑ i, (f i).val

def raw (s : ℕ) (f : Word r m) := ∏ i, r.choose (f i).val * s.choose (f i).val
def chance (s : ℕ) (t : ℝ) (f : Word r m) :=
  (raw s f:ℝ) * exp (t * count f) / (mg r s t)^m

theorem chance_nn (s : ℕ) (t : ℝ) (f : Word r m) : 0 ≤ chance s t f := by
  have := mg_pos r s t
  unfold chance
  positivity

theorem chance_cont (s : ℕ) (f : Word r m) : Continuous (fun t => chance s t f) := by
  have hm : Continuous (mg r s) := continuous_iff_continuousAt.mpr fun x => (mass_diff r s (-1/2) x).continuousAt
  exact Continuous.div (by fun_prop) (hm.pow _) (fun x => pow_ne_zero _ (mg_pos _ _ x).ne')

theorem raw_exp (s : ℕ) (t : ℝ) (f : Word r m) :
    (raw s f:ℝ) * exp (t * count f) =
     ∏ i, term r s (-(1:ℝ)/2) t (f i) := by
  simp only [raw,count,Nat.cast_prod,Nat.cast_sum,Nat.cast_mul,mul_sum,exp_sum,
    ← prod_mul_distrib,term,show (-2:ℝ)*(-1/2)=1 by norm_num,one_mul]

theorem chance_sum (r s m : ℕ) (t : ℝ) :
    ∑ f : Word r m, chance s t f = 1 := by
  simp only [chance,raw_exp,div_eq_mul_inv,← sum_mul]
  rw [← prod_mass]
  exact mul_inv_cancel₀ (pow_ne_zero _ (mg_pos _ _ _).ne')

theorem chance_append (s : ℕ) (t : ℝ) (f : Word r m) (g : Word r n) :
    chance s t (Fin.append f g) = chance s t f * chance s t g := by
  simp only [chance,raw_exp,Fin.prod_univ_add (a:=m) (b:=n),Fin.append_left,Fin.append_right,
    pow_add,div_mul_div_comm]

theorem count_append (f : Word r m) (g : Word r n) :
    count (Fin.append f g) = count f + count g := by
  simp only [count,Fin.sum_univ_add (a:=m) (b:=n),Fin.append_left,Fin.append_right]

theorem chance_count (r s m j : ℕ) (t : ℝ) :
    ∑ f : Word r m with count f = j, chance s t f =
      (coeff r s m j:ℝ) * exp (t*j) / (mg r s t)^m := by
  change _ = (↑(∑ f : Word r m with count f = j, raw s f):ℝ) * _ / _
  rw [Nat.cast_sum,sum_mul,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun f hf => ?_
  rw [chance,(mem_filter.mp hf).2,div_eq_mul_inv]

theorem chance_zero (r s m j : ℕ) :
    ∑ f : Word r m with count f = j, chance s 0 f = colLaw r s m j := by
  simp [chance_count,mg_zero,colLaw]
end
end Occupy
