module
public import Planting.Distance

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

variable {r s r' s' n m d k h : ℕ}

/-- Include all zero denominators in the bad set, irrespective of convention. -/
theorem ratio_limit (P : Params r s d) (Q : Params r' s' d)
    (hk : r+s = r'+s') (sub : (d:ℝ) < critical r s) (sub' : (d:ℝ) < critical r' s')
    (h : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => uniformLaw h (fun e : Instance d (r+s) n => density r' h e = 0 ∨
      η ≤ |density r h e / density r' h e - 1|)) (sizes r s d ⊓ sizes r' s' d) (𝓝 0) := by
  refine rare (fun _ => prob_nn _ _) fun ε hε => ?_
  obtain ⟨t,ht,ht'⟩ := small_density Q sub' h (half_pos hε)
  rw [← hk] at ht'
  have hu := (common_fluctuations P Q hk sub sub' h).div_const ((η*t)^2)
  rw [zero_div] at hu
  filter_upwards [ht'.filter_mono inf_le_right,hu.eventually
    (gt_mem_nhds (half_pos hε))] with n hc hx
  let S := allowed n (d*n/(r+s)) d (r+s) h
  have he := prob_markov (S:=S) (f:=fun e => (density r h e - density r' h e)^2)
    (fun _ _ => sq_nonneg _) (sq_pos_of_pos (mul_pos hη ht))
  refine (prob_mono ?_).trans_lt ((prob_union S _ _).trans_lt
    ((add_lt_add hc (he.trans_lt hx)).trans_le (add_halves ε).le))
  intro e _ hh
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have hd := ht.trans (lt_of_not_ge hn)
  have hg := hh.resolve_left hd.ne'
  rw [div_sub_one hd.ne',abs_div,abs_of_pos hd,le_div_iff₀ hd] at hg
  have hf := (mul_le_mul_of_nonneg_left (le_of_not_ge hn) hη.le).trans hg
  simpa only [sq_abs] using pow_le_pow_left₀ (mul_pos hη ht).le hf 2

end
end Occupy.Statement
