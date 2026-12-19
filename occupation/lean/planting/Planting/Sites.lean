module
public import Planting.Samples

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

variable {r s r' s' n m d k h : ℕ}

/-- The degree-one identity before normalization. Each occurrence of x_i is
centered at r/k, independently of the size of the solution set. -/
theorem signed_sum (P : Params r s d) (X : Batch r s d) (e : Wire X) :
    (∑ x ∈ sol X e, ∑ y ∈ sol X e, -diff X (off x y)) =
      (((r+s:ℕ):ℝ)/X.n) * ∑ i, (∑ x ∈ sol X e, (liftBit x i-freq r s))^2 := by
  let f := fun x : ↥(sol X e) => liftBit x.val
  have hw (x : ↥(sol X e)) : ∑ i, f x i = (Fintype.card (Fin X.n):ℝ)*freq r s := by
    rw [Fintype.card_fin,freq_mul P]
    unfold f liftBit
    rw [sum_boole]
    exact_mod_cast in_bits.mp (sol_bits P x.property)
  have he := overlap f (freq r s) hw
  simp only [f,mismatch_real] at he
  have hc : ((r+s:ℕ):ℝ)/X.n = (d:ℝ)/X.m := by
    rw [div_eq_div_iff (by exact_mod_cast (X.npos P.hr).ne') X.mpos.ne',Nat.cast_add,mul_comm]
    exact X.size.symm
  simp_rw [typical_diff P X,neg_mul,neg_neg,← mul_sum]
  rw [hc,← sum_attach]
  simp_rw [← sum_attach (sol X e) (fun y => typical (Fin X.n) (freq r s) - (off _ y:ℝ))]
  rw [← univ_eq_attach,he]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sum_attach (sol X e) (fun x => liftBit x i - freq r s), ← univ_eq_attach]

theorem factor_freq {I : Type} (S : Finset I) (hn : S.Nonempty) (f : I → ℝ) (p : ℝ) :
    (av S f - p)^2 = (∑ x ∈ S, (f x-p))^2 / (S.card:ℝ)^2 := by
  have hz : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
  rw [av,sum_sub_distrib,sum_const,nsmul_eq_mul,← div_pow,sub_div,mul_div_cancel_left₀ _ hz]

theorem site_le (P : Params r s d) (X : Batch r s d) (e : Wire X) :
    ((r+s:ℕ):ℝ) * siteError r e ≤ pairError r e := by
  simp only [siteError,compatible_eq X]
  split
  next hn =>
    rw [pair_eq P X]
    have hg := sum_le_sum (s:=sol X e) (fun x _ => sum_le_sum (s:=sol X e) fun y _ =>
      neg_le_abs (diff X (off x y)))
    rw [signed_sum P X e] at hg
    refine le_trans ?_ (div_le_div_of_nonneg_right hg (sq_nonneg _))
    simp only [factor_freq _ hn,← Finset.sum_div, Z, freq, Nat.cast_add]
    exact le_of_eq (by ring)
  next =>
    rw [mul_zero]
    exact pair_nn _ _

end
end Occupy.Statement
