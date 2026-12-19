module
public import Occupy.CoefficientBound

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}

def edgeTerm (r s i : ℕ) :=
  (r:ℝ)^i * (s:ℝ)^(r+s-i) * ((r+s).choose i:ℝ)

theorem edgeTerm_center (r s : ℕ) : edgeTerm r s r =
    (r:ℝ)^r * (s:ℝ)^s * ((r+s).choose r:ℝ) := by simp [edgeTerm]

theorem edgeTerm_next (hr : 0 < r) (hs : 0 < s) :
    edgeTerm r s (r+1) = ((r:ℝ)/(r+1:ℝ))*edgeTerm r s r := by
  have he := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq (r+s) r)
  rw [Nat.add_sub_cancel_left] at he
  push_cast at he
  rw [edgeTerm_center,edgeTerm,pow_succ,
    show r+s-(r+1)=s-1 by omega]
  rw [show (s:ℝ)^s=(s:ℝ)^(s-1)*s by rw [← pow_succ,Nat.sub_add_cancel hs]]
  field_simp
  linear_combination he

theorem edgeTerm_prev (hr : 0 < r) (hs : 0 < s) :
    edgeTerm r s (r-1) = ((s:ℝ)/(s+1:ℝ))*edgeTerm r s r := by
  have h := edgeTerm_next hs hr
  rw [edgeTerm,edgeTerm_center,add_comm s r,
    show r+s-(s+1) = r-1 by omega] at h
  have e : (r+s).choose (r-1) = (r+s).choose (s+1) := by
    simpa only [show r+s-(s+1)=r-1 by omega] using
      Nat.choose_symm (n := r+s) (k := s+1) (by omega)
  rw [edgeTerm,edgeTerm_center,e,show r+s-(r-1) = s+1 by omega]
  rw [Nat.choose_symm_add (a := r) (b := s)]
  rw [mul_comm ((r:ℝ)^(r-1)), mul_comm ((r:ℝ)^r)]
  exact h

/-- At the mode the two neighbors together have more mass than the mode. -/
theorem modal_lt (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) :
    2 * edgeTerm r s r < ((r:ℝ)+s)^(r+s) := by
  have hc : 0 < ((r+s).choose r:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have he : 0 < edgeTerm r s r := by rw [edgeTerm_center]; positivity
  have hd : (1:ℝ) < r * (s:ℝ) := by
    exact_mod_cast (show 1 < r*s by nlinarith)
  have h1 : (1:ℝ) < (r:ℝ)/(r+1:ℝ)+(s:ℝ)/(s+1:ℝ) := by
    field_simp
    linarith
  have h2 := mul_lt_mul_of_pos_right h1 he
  rw [add_pow]
  have ht : ({r-1,r,r+1} : Finset ℕ) ⊆ range (r+s+1) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_range]
    omega
  refine lt_of_lt_of_le ?_ (sum_le_sum_of_subset_of_nonneg (f := edgeTerm r s) ht
    (fun i _ _ => by unfold edgeTerm; positivity))
  rw [sum_insert (by simp;omega),sum_insert (by simp),sum_singleton,edgeTerm_prev hr hs,
    edgeTerm_next hr hs]
  linarith only [h2]

theorem total_le_log_two {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    total r s ≤ (r+s)*log 2 := by
  have hn := add_pos hr hs
  have estimate (x : ℝ) (hx : 0 < x) :
      x*(log (r+s)-log 2-log x) ≤ (r+s)/2-x := by
    have hu := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < (r+s)/2/x by positivity)) hx.le
    rw [log_div (by positivity) hx.ne',log_div hn.ne' (by norm_num),mul_sub x (_/_/x),
      mul_div_cancel₀ _ hx.ne',mul_one] at hu
    exact hu
  unfold total
  linarith only [estimate r hr,estimate s hs]

theorem modal_gap (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) :
    log 2 + log ((r+s).choose r) < total r s := by
  have h := modal_lt hr hs hk
  rw [edgeTerm_center] at h
  have hc : 0 < ((r+s).choose r:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hs' := log_lt_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) hc.ne',
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,Nat.cast_add] at hs'
  unfold total
  linarith only [hs']

def critical (r s : ℕ) := 1 / (1 - frac r s)

theorem critical_bounds (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) :
    2 < critical r s ∧ critical r s < (r:ℝ)+s := by
  obtain ⟨hl,hu,he⟩ := rate hr hs hk
  have hp := sub_pos.mpr hu
  rw [critical,lt_div_iff₀ hp,div_lt_iff₀ hp]
  refine ⟨by linarith,?_⟩
  have hg := mul_lt_mul_of_pos_left (modal_gap hr hs hk)
    (show (0:ℝ) < r+s by positivity)
  have hz : (0:ℝ) < total r s := total_pos (by positivity) (by positivity)
  apply lt_of_mul_lt_mul_right _ hz.le
  rw [he] at hg
  linarith only [hg,total_le_log_two (show (0:ℝ) < r by positivity) (show (0:ℝ) < s by positivity)]
end
end Occupy
