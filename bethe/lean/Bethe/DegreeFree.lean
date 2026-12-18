module
public import Bethe.Radius

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph Filter Topology
open scoped Classical


variable {G : Graph} {c W : ℝ} {R k : ℕ}

def freeC (c W : ℝ) := cutC c W + 2 + 8*(2+W)

theorem freeC_lower (c : ℝ) (hW : 0 ≤ W) : 1 ≤ freeC c W ∧ cutC c W ≤ freeC c W := by
  unfold freeC
  constructor <;> linarith only [hW,cutC_le c hW]

theorem radius_small (c : ℝ) (hr : 0 < R) : 1/(2+R:ℝ)^2 ≤ 2 * radiusError c R := by
  have hd := denomR_pos c hr
  have hh : denomR c R ≤ (2+R:ℝ)^2 := (denomR_le _ hr).trans (by nlinarith)
  rw [radiusError,← mul_div_assoc,div_le_div_iff₀ (by positivity) hd,one_mul]
  exact hh.trans (le_mul_of_one_le_left (by positivity) (by linarith only [log_radius R]))

theorem denomR_ratio (c : ℝ) (hk : k ≤ 7*R) : denomR c k ≤ 7*denomR c R := by
  have h : (k:ℝ) ≤ 7*R := by exact_mod_cast hk
  unfold denomR;split
  · exact h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  linarith only [h,Nat.cast_nonneg (α:=ℝ) R]

theorem radius_ratio (c : ℝ) (hr : 0 < R) (hk : R ≤ k) (hg : k ≤ 7*R) :
    radiusError c R ≤ 7 * radiusError c k := by
  have ht := log_le_log (show 0 < 2+(R:ℝ) by positivity) (show 2+(R:ℝ) ≤ 2+k by gcongr)
  have hp : 0 ≤ log (2+k:ℝ) := by linarith only [log_radius k]
  rw [radiusError,radiusError,← mul_div_assoc,div_le_div_iff₀ (denomR_pos c hr)
    (denomR_pos c (hr.trans_le hk))]
  exact (mul_le_mul ht (denomR_ratio c hg) (denomR_pos _ (hr.trans_le hk)).le hp).trans_eq (by ring)

namespace Model

variable (M : Model G)

theorem gap_one (hc : M.c ≤ 1) : M.pressure - M.bethe ≤ 1 := by
  refine (gap_bounds M.hc M.hb M.hw).2.trans ?_
  linarith only [hc,log_le_sub_one_of_pos (show 0 < 1+M.c by have := M.hc;positivity)]

/-- Proposition 10, without a degree bound. -/
theorem degree_free (hc : M.c ≤ 1) (hW : 0 ≤ W) (hw : M.Capped W) (hr : 0 < R) :
    0 ≤ M.pressure - M.bethe ∧
    M.pressure - M.bethe ≤ freeC M.c W * (radiusError M.c R + G.badN R / G.n) := by
  refine ⟨sub_nonneg.mpr M.lower_bound,?_⟩
  let t := cutField M.c W R
  have ht := cutField_pos M.c hW hr
  have he := radius_pos M.c hr
  obtain ⟨ha,hb⟩ := freeC_lower M.c hW
  have hd := div_nonneg (G.badN_nn R) G.n_pos.le
  rw [mul_add]
  rcases le_or_gt 1 t with h|h
  · exact (M.gap_one hc).trans (h.trans ((mul_le_mul_of_nonneg_right hb he.le).trans
      (le_add_of_nonneg_right (mul_nonneg (by linarith only [ha]) hd))))
  have h2 : 2 ≤ R := by
    by_contra! h'
    have hs : R = 1 := by omega
    have hi := cutField_R M.c hW hr
    unfold t at h
    subst R
    simp only [Nat.cast_one,mul_one] at hi
    exact h.not_ge hi
  have hU : 1 ≤ 2 * log (2+R:ℝ) := by linarith only [log_radius R]
  have hi := M.integrated hc hW hw ht h.le (h.le.trans hU) hr
  rw [exp_radius] at hi
  have hs := mul_le_mul_of_nonneg_right (spread_R M.c hW h2) (zero_le_one.trans hU)
  rw [show 4*(2+W)/denomR M.c R * (2*log (2+R:ℝ)) = 8*(2+W)*radiusError M.c R by
    unfold radiusError; ring] at hs
  unfold cutField at hi hs
  have hh := le_mul_of_one_le_left hd ha
  unfold freeC at hh ⊢
  linarith only [hi,hs,radius_small M.c hr,hh]

/-- The short-cycle corollary with the two distinct exponents. -/
theorem girth_free (hc : M.c ≤ 1) (hW : 0 ≤ W) (hw : M.Capped W)
    (hk : 3 ≤ k) (hg : G.GirthAtLeast k) :
    0 ≤ M.pressure - M.bethe ∧
    M.pressure - M.bethe ≤ 7 * freeC M.c W * radiusError M.c k := by
  refine ⟨sub_nonneg.mpr M.lower_bound,?_⟩
  have hp := (freeC_lower M.c hW).1
  have hn := zero_le_one.trans hp
  rcases hk.eq_or_lt with he|he
  · have h0 := radius_pos M.c (show 0 < k by omega)
    have hh : 1 ≤ 7*radiusError M.c k := by
      rw [radiusError,← mul_div_assoc,le_div_iff₀ (denomR_pos _ (by omega))]
      linarith only [denomR_le M.c (show 0 < k by omega),log_radius k,
        show (k:ℝ) = 3 by exact_mod_cast he.symm]
    exact (M.gap_one hc).trans (hh.trans (by linarith only [mul_le_mul_of_nonneg_right hp h0.le]))
  let r := k/4
  have hr : 0 < r := by unfold r;omega
  have hi := (M.degree_free hc hW hw hr).2
  rw [hg.bad_zero (by unfold r;omega : 2*r+1 < k),zero_div,add_zero] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (radius_ratio M.c hr (k:=k)
    (by unfold r;omega) (by unfold r;omega)) hn).trans_eq (by ring))

end Model
end
end Bethe
