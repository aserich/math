module
public import Planting.Planted

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

open Occupy.Planting
variable {r' s' : ℕ}

theorem dual_log_tight (P : Params r s d) (sub : (d:ℝ) < critical r s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m in orders r (r+s) d,
      prob (pool m d (r+s)) (fun e => factors r e = 0 ∨
        B < |log (factors r e) - log (av (pool m d (r+s)) (factors r))|) < ε := by
  obtain ⟨t,ht,he⟩ := dual_small P sub (half_pos hε)
  let u := 4 / ε
  have hu : 0 < u := by unfold u; positivity
  let B := |log t| + |log u| + 1
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [he,sample P] with m hh hn
  let S := pool m d (r+s)
  have hd := prob_markov (S:=S) (f:=rel r S) (fun _ _ => rel_nn _ _ _) hu
  have hc : 0 < av S (factors r) := hn.2
  rw [rel_norm hc] at hd
  have hu' : 1/u < ε/2 := by rw [show 1/u=ε/4 by unfold u; field_simp]; linarith
  refine (prob_mono ?_).trans_lt ((prob_union S _ _).trans_lt
    ((add_lt_add hh (hd.trans_lt hu')).trans_le (add_halves ε).le))
  intro e _ hf
  by_contra! hbad
  have hx := ht.trans hbad.1
  have hz : factors r e ≠ 0 := by
    intro hg
    unfold rel at hx
    rw [hg, zero_div] at hx
    exact (lt_irrefl _ hx)
  obtain hf' | hf' := hf
  · exact hz hf'
  have hg := log_le_log ht hbad.1.le
  have hg' := log_le_log hx hbad.2.le
  rw [← log_div hz (show 0 < av (pool m d (r+s)) (factors r) from hc).ne'] at hf'
  change B < |log (rel r S e)| at hf'
  apply hf'.not_ge
  unfold B
  exact abs_le.mpr ⟨by linarith [neg_abs_le (log t), abs_nonneg (log u)],
    by linarith [le_abs_self (log u),abs_nonneg (log t)]⟩

def tv (r r' : ℕ) (S : Finset (Family m)) :=
  av S (fun E => |rel r S E-rel r' S E|) / 2

theorem dual_tv (P : Params r s d) (Q : Params r' s' d) (hk : r+s = r'+s')
    (sub : (d:ℝ) < critical r s) (sub' : (d:ℝ) < critical r' s') :
    Tendsto (fun m => tv r r' (pool m d (r+s))) (orders r (r+s) d ⊓ orders r' (r+s) d)
      (𝓝 0) := by
  have he := (dual_same P Q hk sub sub').sqrt.div_const 2
  rw [sqrt_zero,zero_div] at he
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (av_nonneg fun _ _ => abs_nonneg _) (by norm_num)) ?_ he
  filter_upwards [(sample P).filter_mono inf_le_left] with m hn
  exact div_le_div_of_nonneg_right (av_root hn.1 _) (by norm_num)

theorem dual_ratio (P : Params r s d) (Q : Params r' s' d) (hk : r+s = r'+s')
    (sub : (d:ℝ) < critical r s) (sub' : (d:ℝ) < critical r' s')
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m => let S := pool m d (r+s); prob S (fun E => rel r' S E = 0 ∨ η ≤ |rel r S E / rel r' S E - 1|))
      (orders r (r+s) d ⊓ orders r' (r+s) d) (𝓝 0) := by
  refine rare (fun _ => prob_nn _ _) fun ε hε => ?_
  obtain ⟨t,ht,ht'⟩ := dual_small Q sub' (half_pos hε)
  rw [← hk] at ht'
  have hu := (dual_same P Q hk sub sub').div_const ((η*t)^2)
  rw [zero_div] at hu
  filter_upwards [ht'.filter_mono inf_le_right,hu.eventually
    (gt_mem_nhds (half_pos hε))] with m hc hx
  let S := pool m d (r+s)
  have he := prob_markov (S:=S) (f:=fun E => (rel r S E - rel r' S E)^2)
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
end Occupy.Dual
