module
public import UE.Truncation

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {n m k : ℕ} {a b c t p s ε δ : ℝ}
variable {x z : ℝ}

def survival (z : ℝ) := 1 - exp (-z)
def density (k : ℕ) (z : ℝ) := z / (k*(survival z)^(k-1))
def ratio (k : ℕ) (p : ℝ) := price p / p^k

theorem surv (hz : 0 < z) : survival z ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)),sub_lt_self _ (exp_pos _)⟩

theorem surv_inc : StrictMono survival :=
  fun _ _ h => sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) _

theorem param (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    ∃ z, 0 < z ∧ survival z = p :=
  ⟨-log (1-p), neg_pos.mpr (log_neg (sub_pos.mpr hp.2) (sub_lt_self _ hp.1)),
    by rw [survival,neg_neg,exp_log (sub_pos.mpr hp.2),sub_sub_cancel]⟩

theorem price_surv (z : ℝ) : price (survival z) = 1 - (1+z)*exp (-z) := by
  rw [price,survival,sub_sub_cancel,log_exp]
  ring

theorem price_trunc (z : ℝ) :
    price (survival z) = (exp z-1-z)*exp (-z) := by
  rw [price_surv]
  have he : exp z * exp (-z) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  linarith only [he]

theorem trunc_price (hz : 0 < z) :
    truncMean z * price (survival z) = z * survival z := by
  rw [truncMean,price_trunc,← mul_assoc,div_mul_cancel₀ _ (tpos hz).ne',survival]
  have he : exp z * exp (-z) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  linarith only [congrArg (z * ·) he]

theorem ratio_root (hk : 0 < k) (hz : 0 < z) (he : truncMean z = k) :
    ratio k (survival z) = density k z := by
  have hh := trunc_price hz
  rw [he] at hh
  have hx := (surv hz).1
  have ht := Nat.sub_add_cancel hk
  rw [ratio,density,div_eq_div_iff (by positivity) (by positivity)]
  calc
    _ = k * price (survival z) * (survival z)^(k-1) := by ring
    _ = _ := by rw [hh,mul_assoc,← pow_succ',ht]

theorem price_diff (hp : p < 1) :
    HasDerivAt price (-log (1-p)) p := by
  have he := (hasDerivAt_id' p).const_sub 1
  have ht := (hasDerivAt_id' p).fun_add ((hasDerivAt_mul_log
    (sub_pos.mpr hp).ne').comp p he)
  convert ht using 1
  · rfl
  ring

theorem ratio_diff (hk : 0 < k) (hz : 0 < z) :
    deriv (ratio k) (survival z) =
      price (survival z) * (truncMean z-k) * ((survival z)^(k-1)/(survival z)^(2*k)) := by
  have hh := surv hz
  have ht := (price_diff hh.2).fun_div ((hasDerivAt_id' (survival z)).fun_pow k)
    (pow_ne_zero _ hh.1.ne')
  change deriv (fun x => price x/x^k) (survival z) = _
  rw [ht.deriv,show -log (1-survival z) = z by
    rw [survival,sub_sub_cancel,log_exp,neg_neg],mul_comm 2 k,pow_mul]
  have he : survival z * survival z ^ (k-1) = survival z ^ k := by
    rw [← pow_succ',Nat.sub_add_cancel hk]
  have hv := congrArg (· * survival z^(k-1)) (trunc_price hz)
  rw [mul_assoc z,he] at hv
  rw [← mul_div_assoc]
  congr 1
  linarith only [hv]

end
end UE

