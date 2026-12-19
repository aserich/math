module
public import Occupy.Bound

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

def gain (t : ℝ) := 2*log (t+1) - (t+1)*log (t+1) + t*log t
def excess (r s : ℕ) := 2*log ((r+s).choose r) - total r s

theorem gain_diff {t : ℝ} (ht : 0 < t) :
    HasDerivAt gain (2/(t+1) - log ((t+1)/t)) t := by
  have h := hasDerivAt_id' t
  have p := h.add_const 1
  have l := p.log (by dsimp;positivity)
  have e := ((l.const_mul 2).fun_sub (p.fun_mul l)).fun_add (h.fun_mul (h.log ht.ne'))
  convert e using 1
  · rfl
  rw [log_div (by positivity) ht.ne']
  field_simp
  ring

theorem gain_strict : StrictMonoOn gain (Ici 1) := by
  have h (x : ℝ) (hx : x ∈ Ici (1:ℝ)) : 0 < x := lt_of_lt_of_le one_pos hx
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x hx => (gain_diff (h x hx)).continuousAt.continuousWithinAt)
  intro x hx
  have pos := h x (interior_subset hx)
  have he : 1 ≤ x := interior_subset hx
  have t : 1 < (x+1)/x := (lt_div_iff₀ pos).mpr (by linarith)
  rw [(gain_diff pos).deriv]
  refine sub_pos.mpr ((log_lt_sub_one_of_pos (one_pos.trans t) t.ne').trans_le ?_)
  field_simp
  linarith

theorem excess_flip (r s : ℕ) : excess r s = excess s r := by
  unfold excess total
  rw [Nat.choose_symm_add,add_comm r s,add_comm (r:ℝ) s]
  ring

theorem excess_step (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    excess r s < excess r (s+1) := by
  have a : 0 < (((r+s).choose r):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have b : 0 < (((r+(s+1)).choose r):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have eq : ((r+s).choose r:ℝ)*(r+s+1:ℝ) = ((r+(s+1)).choose r:ℝ)*(s+1:ℝ) := by
    exact_mod_cast (show (r+s).choose r*(r+s+1)=(r+(s+1)).choose r*(s+1) by
      rw [Nat.choose_mul_succ_eq,show r+s+1-r=s+1 by omega,add_assoc])
  have l := congrArg log eq
  rw [log_mul a.ne' (by positivity),log_mul b.ne' (by positivity)] at l
  have m := gain_strict (show (s:ℝ) ∈ Ici (1:ℝ) by rw [mem_Ici];exact_mod_cast (show 1 ≤ s from hs))
    (show (r+s:ℝ) ∈ Ici (1:ℝ) by rw [mem_Ici]; exact_mod_cast (show 1 ≤ r+s by omega))
    (by simpa using (show (0:ℝ) < r by exact_mod_cast hr))
  unfold gain at m
  unfold excess total
  rw [Nat.cast_add s 1, Nat.cast_one, ← add_assoc (r:ℝ) s 1]
  linarith only [m,l]

theorem excess_nonneg (r s : ℕ) (hr : 0 < r) (hs : 0 < s) : 0 ≤ excess r s := by
  change 1 ≤ s at hs
  induction s,hs using Nat.le_induction with
  | base =>
    rw [excess_flip]
    change 1 ≤ r at hr
    induction r,hr using Nat.le_induction with
    | base => norm_num [excess,total]
    | succ n hn ih => exact ih.trans (excess_step 1 n Nat.one_pos hn).le
  | succ n hn ih => exact ih.trans (excess_step r n hr hn).le

theorem excess_pos (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (k : 3 ≤ r+s) :
    0 < excess r s := by
  by_cases h : s = 1
  · subst s
    rw [excess_flip]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    exact (excess_nonneg 1 t Nat.one_pos (by omega)).trans_lt
      (excess_step 1 t Nat.one_pos (by omega))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  exact (excess_nonneg r t hr (by omega)).trans_lt (excess_step r t hr (by omega))

theorem strict_binom (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    log ((r+s).choose r) < total r s := by
  have hp : 0 < (((r+s).choose r):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have a : (r:ℝ)^r * (s:ℝ)^s * ((r+s).choose r:ℝ) < ((r:ℝ)+s)^(r+s) := by
    rw [add_pow]
    have h := Finset.single_lt_sum (f:=fun i => (r:ℝ)^i*(s:ℝ)^(r+s-i)*((r+s).choose i:ℝ))
      hr.ne (Finset.mem_range.mpr (show r < r+s+1 by omega))
      (Finset.mem_range.mpr (show 0 < r+s+1 by omega))
      (by simp; positivity) (fun i _ _ => by positivity)
    rwa [show r+s-r=s by omega] at h
  have b := log_lt_log (by positivity) a
  rw [log_mul (by positivity) hp.ne',log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_add] at b
  unfold total
  linarith only [b]

end
end Occupy

