module
public import UE.Critical

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {n m k : ℕ} {a b c t p s ε δ : ℝ}
variable {x z : ℝ}

structure UpperBranch (k : ℕ) (z : ℝ) : Prop where
  pos : 0 < z
  above : k ≤ truncMean z

theorem UpperBranch.mono (hz : UpperBranch k z) (hx : z ≤ x) : UpperBranch k x :=
  ⟨hz.pos.trans_le hx,hz.above.trans (trunc_inc.monotoneOn hz.pos (hz.pos.trans_le hx) hx)⟩

theorem branch_sign (hz : UpperBranch k z) :
    (k-1:ℝ)*z < exp z-1 := by
  have hs := trunc_deriv_pos hz.pos
  rw [(trunc_deriv hz.pos).deriv] at hs
  have hp := tpos hz.pos
  have hh := (le_div_iff₀ hp).mp hz.above
  have hb := (div_pos_iff_of_pos_right (sq_pos_of_pos hp)).mp hs
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [hb,mul_le_mul_of_nonneg_right hh hz.pos.le]

theorem density_inc (hk : 3 ≤ k) (hz : UpperBranch k z) :
    StrictMonoOn (density k) (Set.Ici z) := by
  have ht : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he (x : ℝ) (hx : z ≤ x) :
      HasDerivAt (density k) ((k * survival x ^ (k-1) -
        x * (k * ((k:ℝ)-1) * survival x ^ (k-2) * exp (-x))) /
        (k*survival x^(k-1))^2) x := by
    have h := (hasDerivAt_id' x).fun_div
      (((((hasDerivAt_id' x).neg.exp).const_sub 1).fun_pow (k-1)).const_mul (k:ℝ))
      (show (k:ℝ) * survival x^(k-1) ≠ 0 from
        mul_ne_zero ht.ne' (pow_ne_zero _ (surv (hz.pos.trans_le hx)).1.ne'))
    convert h using 1
    · rfl
    simp only [Pi.neg_apply,Nat.cast_sub (show 1 ≤ k by omega),
      show k-1-1 = k-2 from by omega,Nat.cast_one,survival]
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x hx => (he x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hl : z ≤ x := interior_subset hx
  rw [(he x hl).deriv]
  have hu := (surv (hz.pos.trans_le hl)).1
  refine div_pos (sub_pos.mpr ?_) (by positivity)
  have hp : (k-1:ℝ)*x*exp (-x) < survival x := by
    have hs := mul_lt_mul_of_pos_right (branch_sign (hz.mono hl)) (exp_pos (-x))
    rw [sub_mul (exp x),← exp_add,add_neg_cancel,exp_zero,one_mul] at hs
    exact hs
  have hs := mul_lt_mul_of_pos_left hp (mul_pos ht (pow_pos hu (k-2)))
  rw [show survival x^(k-1) = survival x^(k-2) * survival x from
    by rw [← pow_succ,show k-2+1=k-1 by omega]]
  linarith only [hs]

end
end UE

