module
public import OnePool.MomentBlocks

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}

/-!
If the stability test is violated, a finite trial already has strictly
profitable second variation. Damped iterations of the channel suffice.
This avoids any regularity assumption on the log likelihood at infinity.
-/
theorem convex_moment (i : ℕ) : CTest (fun p => mon i (mag p)) := by
  refine ⟨mon_ct i,?_⟩
  intro p q r a b ha hb he hr
  have hw (z : ℝ) : mon i z = |z|^(2*(i+1)) := by
    rw [mon,pow_mul,pow_mul, sq_abs]
  rw [hw,hw,hw,mag,hr.average]
  have hl : |a * mag p + b * mag q| ≤ a * |mag p| + b * |mag q| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (pow_le_pow_left₀ (abs_nonneg _) hl _).trans
    ((convexOn_pow _).2 (abs_nonneg _) (abs_nonneg _) ha hb he)

def evolve (L : Rate Bool) (x : Belief) := out fair (send 1 x ⋆ₛ L)

theorem evolve_le (hL : Chan L a) (x : Belief) : pairCost (evolve L x) (evolve L x) ≤
    pairCost x x := by
  apply pair_le
  intro i
  rw [← moments_single x i]
  exact (send_chan _ _).learn hL fair _ (convex_moment i)

theorem evolve_bh (hL : Chan L a) (x : Belief) :
    bh (evolve L x) = bh x * bh (out fair L) := by
  rw [evolve,bh_both (send_chan _ _) hL,bh_single]

def damp (L : Rate Bool) (t : ℝ) (x : Belief) := chord fair x (evolve L x) t

def rateSq (u t : ℝ) := (1-t)^2 + 2*t*(1-t)*u + t^2

theorem damp_cost {u : ℝ} (hL : Chan L a) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : pairCost x (evolve L x) ≤ u * pairCost x x) :
    pairCost (damp L t x) (damp L t x) ≤ rateSq u t * pairCost x x := by
  rw [damp,pair_square _ _ ht,rateSq,add_mul,add_mul,mul_assoc (2*t*(1-t))]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (mul_nonneg zero_le_two ht.1) (sub_nonneg.mpr ht.2))))
    (mul_le_mul_of_nonneg_left (evolve_le hL x) (sq_nonneg _))

def passes (L : Rate Bool) (t : ℝ) : ℕ → Belief
  | 0 => pureLaw fair
  | n+1 => damp L t (passes L t n)

theorem damped (hL : Chan L a) (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    bh (passes L t n) = (1-t+t*bh (out fair L))^n := by
  induction n with
  | zero => rw [passes,bh_blank,pow_zero]
  | succ n ih =>
    rw [passes,damp,bh_line _ _ ht,evolve_bh hL,ih,pow_succ]
    ring

theorem slower {u : ℝ} (hL : Chan L a) (hu : 0 ≤ u) (hh : u < bh (out fair L)) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ n,
      u * pairCost (passes L t n) (passes L t n) <
        pairCost (passes L t n) (evolve L (passes L t n)) := by
  let B := bh (out fair L)
  let t := (B-u)/4
  have hb : B ∈ Set.Icc (0:ℝ) 1 := bh_range _
  have hp : 0 < t := by unfold t; exact div_pos (sub_pos.mpr hh) (by norm_num)
  have ht : t ≤ 1/4 := by unfold t;linarith [hb.2]
  have hm : t ∈ Set.Ioo (0:ℝ) 1 := ⟨hp,by linarith⟩
  have hq := Set.Ioo_subset_Icc_self hm
  let r := 1-t+t*B
  have hr : 1/2 < r := by unfold r; linarith [mul_nonneg hp.le hb.1]
  have hr' : 0 < r := by linarith
  have hc : 0 ≤ rateSq u t := by
    have := sub_nonneg.mpr hq.2
    unfold rateSq
    positivity
  have hs : √(rateSq u t) < r := by
    have he : r^2 - rateSq u t = t^2 * (7-8*t+B^2) := by
      unfold r rateSq t; ring
    have hg : 0 < 7-8*t+B^2 := by linarith [sq_nonneg B]
    have hm' := mul_pos (sq_pos_of_pos hp) hg
    nlinarith [Real.sqrt_nonneg (rateSq u t),Real.sq_sqrt hc]
  refine ⟨t,hm,?_⟩
  by_contra! h
  let q := passes L t
  let C := √(pairCost (q 0) (q 0))
  have hk (n : ℕ) : pairCost (q n) (q n) ≤ rateSq u t ^ n * pairCost (q 0) (q 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (damp_cost hL hq (h n)).trans (mul_le_mul_of_nonneg_left ih hc)
  let s := √(rateSq u t)
  have hbound (n : ℕ) : (1:ℝ) ≤ ((1/2)/r)^n + (n:ℝ)*(s/r)^n*(8*C) := by
    have hl := Real.sqrt_le_sqrt (hk n)
    have hsr : √(rateSq u t ^ n) = s^n := by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (rateSq u t)) n),← pow_mul,
        Nat.mul_comm n,pow_mul,Real.sq_sqrt hc]
    rw [Real.sqrt_mul (pow_nonneg hc _),hsr] at hl
    have hd : r^n ≤ ((1:ℝ)/2)^n + n*(8*(s^n*C)) :=
      (damped hL hq n).symm.trans_le ((spectral_test (q n) n).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hl (by norm_num)) (by positivity))))
    rw [div_pow _ r,div_pow s r]
    have hd' := div_le_div_of_nonneg_right hd (pow_nonneg hr'.le n)
    rw [div_self (pow_ne_zero _ hr'.ne')] at hd'
    exact hd'.trans_eq (by ring)
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2)/r by positivity)
    ((div_lt_one hr').mpr hr)
  have hd := tendsto_self_mul_const_pow_of_abs_lt_one (r:=s/r)
    (by rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hr'.le)]; exact (div_lt_one hr').mpr hs)
  have hlim := ge_of_tendsto' (hl.add (hd.mul_const (8*C))) hbound
  norm_num at hlim

theorem profitable {κ : ℝ} (hL : Chan L a) (hκ : 0 < κ)
    (h : 1 < κ * bh (out fair L)) :
    ∃ x, pairCost x x < κ * pairCost x (evolve L x) := by
  have hh : κ⁻¹ < bh (out fair L) := (inv_lt_iff_one_lt_mul₀ hκ).mpr (by rwa [mul_comm])
  obtain ⟨t,_,n,hn⟩ := slower hL (inv_nonneg.mpr hκ.le) hh
  exact ⟨passes L t n,(inv_mul_lt_iff₀ hκ).mp hn⟩
end Stability
end Codes.Density
