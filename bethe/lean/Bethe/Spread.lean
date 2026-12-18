module
public import Bethe.LogDistance

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology
open scoped Classical

variable {c w x y W t s L : ℝ}


def initialSpread (W t : ℝ) := 4*(2+W)/t
def spread (c W t : ℝ) (k : ℕ) := exp (-(k:ℝ)*rate c W t)*initialSpread W t

theorem initial_pos (hW : 0 ≤ W) (ht : 0 < t) : 0 < initialSpread W t := by
  unfold initialSpread;positivity

theorem spread_pos (c : ℝ) (hW : 0 ≤ W) (ht : 0 < t) (k : ℕ) : 0 < spread c W t k :=
  mul_pos (exp_pos _) (initial_pos hW ht)

@[simp] theorem spread_zero (c W t : ℝ) : spread c W t 0 = initialSpread W t := by simp [spread]

theorem spread_succ (c W t : ℝ) (k : ℕ) :
    spread c W t (k+1) = exp (-rate c W t) * spread c W t k := by
  unfold spread;rw [← mul_assoc,← exp_add];push_cast;ring_nf

theorem g_ratio_lower (hc : 0 < c) (hw : 0 ≤ w) (x : ℝ) :
    w * (exp x-1) ≤ g c w x * ((1+w)*exp x+c) := by
  have ha : 0 < (1+w)*exp x+c := by positivity
  have hb : 0 < exp x+c+w := by positivity
  have hh := log_le_sub_one_of_pos (div_pos hb ha)
  rw [← inv_div,log_inv,inv_div,le_sub_iff_add_le,le_div_iff₀ ha] at hh
  unfold g
  linarith only [hh]

theorem g_first (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W)
    (ht : 0 < t) (ht' : t ≤ 1) (hx : t ≤ x) (y : ℝ) :
    g c w y ≤ exp (initialSpread W t) * g c w x := by
  have ha := ht.trans_le hx
  have hn := g_nn hc hw ha.le
  have hu : w * (t/4*exp x) ≤ g c w x * ((2+W)*exp x) := by
    have hb := mul_le_mul_of_nonneg_right (exp_gap ht ht' ((half_le_self ht.le).trans hx)) (exp_pos x).le
    rw [sub_mul,one_mul,← exp_add,neg_add_cancel,exp_zero] at hb
    refine (mul_le_mul_of_nonneg_left hb hw).trans ((g_ratio_lower hc hw x).trans
      (mul_le_mul_of_nonneg_left ?_ hn))
    linarith only [one_le_exp_iff.mpr ha.le,hc1,mul_le_mul_of_nonneg_right hw' (exp_pos x).le]
  rw [← mul_assoc,← mul_assoc, mul_le_mul_iff_left₀ (exp_pos x)] at hu
  have h : w ≤ initialSpread W t * g c w x := by
    rw [initialSpread,div_mul_eq_mul_div,le_div_iff₀ ht]
    linarith only [hu]
  have h' : log (1+w) ≤ w := by
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+w)]
  refine (g_le hc hw y).trans (h'.trans (h.trans (mul_le_mul_of_nonneg_right ?_ hn)))
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem bunch {X : Type*} (S : Finset X) {p q : X → ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L)
    (h : ∀ a ∈ S, p a ≤ exp L * q a) :
    s + ∑ a ∈ S, p a ≤ exp L * (s + ∑ a ∈ S, q a) := by
  rw [mul_add,Finset.mul_sum]
  exact add_le_add (le_mul_of_one_le_left hs (one_le_exp_iff.mpr hL)) (sum_le_sum h)

theorem spread_limit (c : ℝ) (hW : 0 ≤ W) (ht : 0 < t) :
    Tendsto (spread c W t) atTop (𝓝 0) := by
  have hd := rate_pos c hW ht
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-(rate c W t))).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  unfold spread
  simpa only [neg_mul,← mul_neg,exp_nat_mul,zero_mul] using
    (hh.mul_const (initialSpread W t))

end
end Bethe
