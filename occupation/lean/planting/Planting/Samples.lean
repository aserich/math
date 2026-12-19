module
public import Planting.AverageOffset
public import Planting.Quotient

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

variable {r s r' s' n m d k h : ℕ}

def compatible (r : ℕ) (e : Matching n m d k) :=
  univ.filter (fun x : Fin n → Bool => ∀ j : Fin m,
    (univ.filter (fun i : Fin k => x (e.symm (j,i)).1 = true)).card = r)

/-- Mean absolute deviation over all ordered pairs of solutions, including
the diagonal. It is zero on an unsatisfiable instance. -/
def pairError (r : ℕ) (e : Matching n m d k) :=
  let S := compatible r e
  (∑ x ∈ S, ∑ y ∈ S, |(k:ℝ) * off x y / n - (r:ℝ) * (k-r:ℝ) / k|) /
    (socketSolutions r e)^2

/-- Average squared error from the same prescribed frequency. -/
def siteError (r : ℕ) (e : Matching n m d k) :=
  let S := compatible r e
  if S.Nonempty then
    (∑ i, (av S (fun x => liftBit x i) - (r:ℝ)/k)^2) / n
  else 0

theorem compatible_eq (X : Batch r s d) (e : Wire X) :
    compatible r e = sol X e := by
  ext x
  simp only [compatible,mem_filter,in_masks,deliver,pop,in_sol,mem_univ,true_and]
  rfl

theorem pair_numerator (P : Params r s d) (X : Batch r s d) (j : ℕ) :
    ((r+s:ℕ):ℝ)*j/X.n - (r:ℝ)*(((r+s:ℕ):ℝ)-r)/((r+s:ℕ):ℝ) = diff X j := by
  have hn : (0:ℝ) < X.n := by exact_mod_cast X.npos P.hr
  have hm := X.mpos
  rw [diff,loc,mid,Nat.cast_add,add_sub_cancel_left]
  congr 1
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z*j) X.size]

theorem pair_eq (P : Params r s d) (X : Batch r s d) (e : Wire X) :
    pairError r e = (∑ x ∈ sol X e, ∑ y ∈ sol X e, |diff X (off x y)|) / (Z X e)^2 := by
  simp only [pairError,compatible_eq X,socket_eq X,pair_numerator P X]

theorem pair_nn (r : ℕ) (e : Matching n m d k) : 0 ≤ pairError r e :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)

theorem weighted_pair (P : Params r s d) (X : Batch r s d) :
    av univ (fun e => (Y X e)^2 * pairError r e) = offset X := by
  unfold offset
  rw [← pair_average P X (fun j => |diff X j|), ← av_div]
  apply av_congr
  intro e _
  rw [Y,div_pow,pair_eq P X]
  by_cases hn : Z X e = 0
  · have hh : sol X e = ∅ := card_eq_zero.mp (by exact_mod_cast (show (#(sol X e):ℝ) = 0 from hn))
    simp [hh]
  rw [div_mul_div_comm]
  field_simp

end
end Occupy.Statement
