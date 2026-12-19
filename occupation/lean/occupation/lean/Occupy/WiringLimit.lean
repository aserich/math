module
public import Occupy.SmallBall

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L l : ℕ}

def accurate (A : Batch r s d) (ε z : ℝ) :=
  0 < z ∧ |log z / A.n - density r s d| < ε

theorem between (P : Params r s d) {ε : ℝ} (hε : 0 < ε) (hx : 0 < x) (hy : 0 < y) :
    ∀ᶠ A in large r s d, ∀ e : Wire A, x < Y A e → Y A e < y → accurate A ε (Z A e) := by
  have he (c : ℝ) (hc : 0 < c) :
      Tendsto (fun A => log (c * firstZ A) / A.n) (large r s d) (𝓝 (density r s d)) := by
    have hh := (tendsto_const_nhds (x:=log c)).div_atTop (many_nR P.hr P.hd (s:=s))
    have hg := hh.add (log_firstZ P)
    rw [zero_add] at hg
    exact hg.congr fun A => by rw [log_mul hc.ne' (firstZ_pos A).ne',add_div]
  filter_upwards [(he x hx).eventually (lt_mem_nhds
      (sub_lt_self (density r s d) hε)),(he y hy).eventually
        (gt_mem_nhds (lt_add_of_pos_right (density r s d) hε))] with X h g e ha hb
  have hv := firstZ_pos X
  have ha' := (lt_div_iff₀ hv).mp ha
  have hb' := (div_lt_iff₀ hv).mp hb
  have hp := mul_pos hx hv
  have hz := hp.trans ha'
  have hu := X.npos P.hr
  refine ⟨hz,abs_lt.mpr ⟨?_,?_⟩⟩
  · have := lt_trans h (div_lt_div_of_pos_right (log_lt_log hp ha') (by positivity))
    linarith
  · have := lt_trans (div_lt_div_of_pos_right (log_lt_log hz hb') (by positivity)) g
    linarith

theorem wiring_error (P : Params r s d) (sub : (d:ℝ) < critical r s)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun A => prob univ (fun e => ¬accurate A ε (Z A e))) (large r s d) (𝓝 0) := by
  refine rare (fun _ => prob_nn _ _) ?_
  intro u hu
  obtain ⟨x,hx,h⟩ := small_Y P sub (half_pos hu)
  obtain ⟨y,hy,g⟩ := upper_Y P (half_pos hu)
  filter_upwards [h,between P hε hx hy] with X hX he
  refine lt_of_le_of_lt (prob_mono ?_) ((prob_union univ
    (fun e => Y X e ≤ x) (fun e => y ≤ Y X e)).trans_lt ?_)
  · intro e _ hh
    by_contra! h
    exact hh (he e h.1 h.2)
  · linarith only [hX,g X]

theorem wiring_below (P : Params r s d) (sub : (d:ℝ) < critical r s)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun A => prob univ (fun e => accurate A ε (Z A e))) (large r s d) (𝓝 1) := by
  have h := (wiring_error P sub hε).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun X => ?_
  rw [prob_compl (wire_ne X),sub_sub_cancel]
end
end Occupy
