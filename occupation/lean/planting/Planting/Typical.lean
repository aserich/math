module
public import Planting.Sites

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

variable {r s r' s' n m d k h : ℕ}

theorem typical_pairs (P : Params r s d) (sub : (d:ℝ) < critical r s)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun X => prob (univ : Finset (Wire X))
      (fun e => t ≤ pairError r e ∨ t ≤ siteError r e)) (large r s d) (𝓝 0) := by
  refine rare (fun _ => prob_nn _ _) fun ε hε => ?_
  obtain ⟨b,hb,hb'⟩ := small_Y P sub (half_pos hε)
  have he := (offset_limit P sub).div_const (b^2*t)
  rw [zero_div] at he
  filter_upwards [hb',he.eventually (gt_mem_nhds (half_pos hε))] with X hc hx
  have hm := prob_markov (S:=univ) (f:=fun e => Y X e ^2 * pairError r e)
    (fun e _ => mul_nonneg (sq_nonneg _) (pair_nn _ _)) (show 0 < b^2*t by positivity)
  rw [weighted_pair P] at hm
  refine (prob_mono ?_).trans_lt ((prob_union univ _ _).trans_lt
    ((add_lt_add hc (hm.trans_lt hx)).trans_le (add_halves ε).le))
  intro e _ hh
  refine or_iff_not_imp_left.mpr fun hn => ?_
  refine mul_le_mul (pow_le_pow_left₀ hb.le (le_of_not_ge hn) 2) ?_ ht.le (sq_nonneg _)
  rcases hh with hh|hh
  · exact hh
  have hk : (1:ℝ) ≤ ((r+s:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ r+s by have := P.hk; omega)
  exact (hh.trans (le_mul_of_one_le_left (ht.le.trans hh) hk)).trans (site_le P X e)

theorem conditional_pairs (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => uniformLaw h (fun e : Instance d (r+s) n =>
       t ≤ pairError r e ∨ t ≤ siteError r e)) (sizes r s d) (𝓝 0) := by
  refine index_limit P (fun n m => prob (allowed n m d (r+s) h)
     (fun e => t ≤ pairError r e ∨ t ≤ siteError r e)) ?_
  have he := (typical_pairs P sub ht).div (avoid_limit P h) (exp_pos _).ne'
  rw [zero_div] at he
  refine squeeze_zero (fun _ => prob_nn _ _) (fun X => ?_) he
  exact av_restrict (avoid h X) (fun _ => by split <;> norm_num)

end
end Occupy.Statement
