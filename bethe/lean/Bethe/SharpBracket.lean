module
public import Bethe.RatioGain
@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

namespace Gain
variable {c W w t σ x y u : ℝ}

def frac (c W σ : ℝ) (k : ℕ) := 1-exp (-(k:ℝ)*(factor c W*σ))
def err (c W σ : ℝ) (k : ℕ) := 4*exp (-(k:ℝ)*(factor c W*σ))

theorem frac_unit (c : ℝ) (hW : 0 ≤ W) (hs : 0 < σ) (k : ℕ) : UnitProb (frac c W σ k) := by
  have ha := (strength_bounds c hW).1
  unfold frac factor
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by rw [neg_mul];exact neg_nonpos.mpr (by positivity))),
    sub_le_self _ (exp_pos _).le⟩

theorem frac_step (c : ℝ) (W σ : ℝ) (k : ℕ) :
    frac c W σ (k+1) ≤ frac c W σ k + factor c W * σ * (1-frac c W σ k) := by
  let a := factor c W * σ
  have he : exp (-((↑(k+1):ℝ))*a) = exp (-(k:ℝ)*a)*exp (-a) := by
    rw [← exp_add];push_cast;ring_nf
  unfold frac
  change 1-exp (-((↑(k+1):ℝ))*a) ≤ 1-exp (-(k:ℝ)*a)+a*(1-(1-exp (-(k:ℝ)*a)))
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-a)) (exp_pos (-(k:ℝ)*a)).le]

theorem step (hc : 0 < c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ W)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : 0 < σ)
    (hsq : σ^2 ≤ t) (hcu : ¬c<1 → σ^3 ≤ t^2) (k : ℕ)
    (hx : 0 ≤ x) (h : frac c W σ k ^ 2*y+(1-frac c W σ k ^ 2)*t ≤ x) :
    frac c W σ (k+1)^2 * g c w y ≤ g c w x := by
  rcases le_total 0 y with hy|hy
  · have hW := hw.trans hw'
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frac_unit c hW hs (k+1)).1
        (frac_step c W σ k) 2) (g_nn hc hw hy)).trans
      (contract hc hc1 hw hw' ht ht' (frac_unit c hW hs _) hs hsq hcu hy h)
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ((g_mono hc hw hy).trans_eq
    (g_zero ..))).trans (g_nn hc hw hx)

theorem spin_error (hc : 0 < c) (hc1 : c ≤ 1) (hx : 0 ≤ x)
    (hu : UnitProb u) (h : u^2*y ≤ x) :
    spin c y - spin c x ≤ 4*(1-u) := by
  rcases le_total u (1/2) with hl|hl
  · linarith only [hl,spin_lt hc y,(spin_unit hc x).1]
  have hp : 0 < u := by linarith
  have hn := log_nonpos hp.le hu.2
  have hh : y ≤ exp (-(2*log u))*x := by
    rw [exp_neg,two_mul,exp_add,exp_log hp,← sq,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    simpa only [mul_comm] using h
  have hz := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hz
  have hz' := mul_le_mul_of_nonneg_right hz hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne'] at hz'
  linarith only [mul_le_mul_of_nonneg_left hl (neg_nonneg.mpr hn),hz',
    spin_scale hc hc1 hx (by linarith : 0 ≤ -(2*log u)) hh]
end Gain

namespace Model
open Gain
variable {G : Graph} {M : Model G} {x : G.V → ℝ} {u : G.Dart → ℝ} {o : G.V}
  {z : G.Dart} {t s W σ : ℝ} {R k r : ℕ}

theorem sharp_local (hc : M.c ≤ 1) (hw : M.Capped W)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : 0 < σ)
    (hsq : σ^2 ≤ t) (hcu : ¬M.c<1 → σ^3 ≤ t^2) (hb : M.AtLeast t) (hu : M.BP u)
    (h : G.Forest (G.ball o R)) (hr : r+k < R) (hz : G.close o r (G.src z)) :
    frac M.c W σ k ^ 2 * M.receive u z ≤
      M.receive (M.treeMsg (G.inner (G.ball o R))) z := by
  induction k generalizing r z with
  | zero =>
    simp only [frac,Nat.cast_zero,neg_zero,zero_mul,exp_zero,sub_self,zero_pow (by decide : 2≠0)]
    exact g_nn M.hc (M.hw _) (ht.le.trans (tree_lower hb _ _))
  | succ k ih =>
    have hs' : G.close o (r+1) (G.src (G.rev z)) := by
      rw [src_rev]
      exact hz.hop ⟨_,G.dart_link z⟩
    apply Gain.step M.hc hc (M.hw _) (hw _) ht ht' hs hsq hcu k (ht.le.trans (tree_lower hb _ _))
    rw [hu,M.tree_step h (inner_ports hs' (by omega))]
    unfold update
    rw [mul_add,Finset.mul_sum,add_right_comm]
    apply add_le_add _ (sum_le_sum fun y hy =>
      ih (r:=r+1) (by omega) (by rw [(mem_children.mp hy).2];exact hs'))
    have ha := frac_unit M.c ((M.hw z.1).trans (hw _)) hs k
    have hq : frac M.c W σ k ^ 2 ≤ 1 := by nlinarith only [ha.1,ha.2]
    linarith only [mul_le_mul_of_nonneg_left (hb (G.src (G.rev z))) (sub_nonneg.mpr hq)]

theorem sharp_good (hc : M.c ≤ 1) (hW : 0 ≤ W) (hw : M.Capped W)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : 0 < σ)
    (hsq : σ^2 ≤ t) (hcu : ¬M.c<1 → σ^3 ≤ t^2) (hb : M.AtLeast t) (hx : M.Optimizer x)
    (h : G.Forest (G.ball o R)) (hr : 0 < R) :
    x o - M.plusMean o univ ∅ ≤ err M.c W σ (R-1) := by
  let D := G.inner (G.ball o R)
  have hf : M.plusMean o D ∅ ≤ M.plusMean o univ ∅ :=
    M.free_subset ∅ (subset_univ _) (M.clr_mono o)
  refine (sub_le_sub_left hf _).trans ?_
  rw [← local_spin,hx.spin]
  have ha := frac_unit M.c hW hs (R-1)
  have he : err M.c W σ (R-1) = 4*(1-frac M.c W σ (R-1)) := by simp [err,frac]
  rw [he]
  apply spin_error M.hc hc ((M.hb _).trans (M.local_lower D _)) ha
  rw [show D = G.inner (G.ball o R) from rfl,M.tree_root h (inner_ports (.self 0) hr)]
  unfold Model.strength Graph.star
  rw [mul_add,Finset.mul_sum]
  apply add_le_add (mul_le_of_le_one_left (M.hb _) (by nlinarith only [ha.1,ha.2]))
  apply sum_le_sum
  intro z hz
  exact sharp_local hc hw ht ht' hs hsq hcu hb hx.bp h (r:=0) (by omega) (by rw [mem_ports.mp hz];exact .self _)

theorem sharp_mean (hc : M.c ≤ 1) (hW : 0 ≤ W) (hw : M.Capped W)
    (ht : 0 < t) (ht' : t ≤ 1) (hp : 0 < σ) (hsq : σ^2 ≤ t) (hcu : ¬M.c<1 → σ^3 ≤ t^2) (hs : t ≤ s) (hb : M.AtLeast s)
    (hx : M.Optimizer x) (hr : 0 < R) :
    (∑ i, x i) / G.n ≤ (∑ i, M.plusMean i univ ∅) / G.n +
      err M.c W σ (R-1) + G.badN R/G.n * exp (-s) := by
  have hd : 0 < err M.c W σ (R-1) := by unfold err; positivity
  have hi (i : G.V) : x i - M.plusMean i univ ∅ ≤
      err M.c W σ (R-1) + (if G.Bad R i then exp (-s) else 0) := by
    by_cases h : G.Bad R i
    · rw [ite_eq_left h]
      exact ((sub_le_sub_right (hx.1 i).2 _).trans (M.tail_mean hb _)).trans
        ((mul_le_of_le_one_left (exp_pos _).le hc).trans (le_add_of_nonneg_left hd.le))
    rw [ite_eq_right h,add_zero]
    exact sharp_good hc hW hw ht ht' hp hsq hcu (fun j => hs.trans (hb j)) hx (not_not.mp h) hr
  have hh := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_univ] at hh
  have ht0 := G.n_pos
  change (∑ i, x i) - (∑ i, M.plusMean i univ ∅) ≤ G.n * _ + G.badN R * exp (-s) at hh
  field_simp
  linarith only [hh]

end Model
end
end Bethe
