module
public import UE.Slope

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}

theorem volume_dj (P : UE.Dist V) (k m : ℕ) :
    Monotone fun j => volume P k m (j+1) - volume P k m j := by
  apply monotone_nat_of_le_succ
  intro j
  simp only [volume_unary]
  apply Dist.mono
  intro x
  rw [iid_succ]
  refine (P.const _).symm.trans_le (P.mono fun v => (iid P j).mono fun y => ?_)
  unfold share
  rw [block_unary]
  exact rate_mono P ((block_ok x y).mono (token_gain v))

theorem volume_dm (P : UE.Dist V) (k j : ℕ) :
    Monotone fun m => volume P k (m+1) j - volume P k m j := by
  apply monotone_nat_of_le_succ
  intro m
  simp only [volume_edge]
  rw [iid_succ]
  refine ((iid P k).const _).symm.trans_le ((iid P k).mono fun u => ?_)
  refine (iid (iid P k) m).mono fun x => (iid P j).mono fun y => ?_
  apply pow_le_pow_left₀ (rate_mem _ _).1
  unfold share
  rw [block_edge]
  exact rate_mono P ((block_ok x y).mono (inside_gain u))

theorem convex_end {f : ℕ → ℝ} (h : Monotone fun j => f (j+1) - f j)
    (j l : ℕ) : f (j+l) - f j ≤ l * (f (j+l+1) - f (j+l)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]
    have he : f (j+l+1) - f (j+l) ≤ f (j+l+1+1) - f (j+l+1) := h (Nat.le_succ (j+l))
    linarith only [ih,he,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) l)]

theorem volume_support_far (P : UE.Dist V) (k m j : ℕ) (hp : 0 ≤ p) (hh : 0 < h) :
    p^k + tilt k p * ((volume P k m (j+h) - volume P k m j) / h - p) ≤
      volume P k (m+1) (j+h) - volume P k m (j+h) := by
  refine le_trans ?_ (volume_support P k m (j+h) hp)
  have ht : 0 ≤ tilt k p := mul_nonneg (by positivity) (pow_nonneg hp _)
  gcongr
  rw [div_le_iff₀ (by exact_mod_cast hh : (0:ℝ) < h),mul_comm]
  exact convex_end (volume_dj P k m) j h

end
end UE

