module
public import Bethe.Processing

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real
open scoped Classical

variable {p a b δ : ℝ}

/-- Cost of regularizing the two masses by an additive pseudo-count.
Its information loss telescopes under repeated conditioning. -/
def loss (δ a : ℝ) := jointH a δ + jointH (1-a) δ
def lossCap (δ : ℝ) := 2*δ*(2-log δ)
def dropLoss (p δ a b : ℝ) := loss δ (avg p a b) - avg p (loss δ a) (loss δ b)
def smooth (p δ a b : ℝ) := cost p (a+δ) (b+δ) + cost p (1-a+δ) (1-b+δ)

theorem joint_nn (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ jointH a b := by
  have h := joint_add ha (b:=0) le_rfl (c:=0) le_rfl hb
  simpa [jointH] using h

theorem joint_le (ha : UnitProb a) (hd : 0 < δ) (hd' : δ ≤ 1) :
    jointH a δ ≤ δ*(2-log δ) := by
  have h := joint_cross ha.1 hd.le zero_le_one hd.le (fun _ => one_pos) (fun _ => hd)
  rw [log_div one_ne_zero (by positivity),log_one,log_div hd.ne' (by positivity)] at h
  have ht : 0 ≤ log (1+δ) := log_nonneg (le_add_of_nonneg_right hd.le)
  have h1 := mul_le_of_le_one_left ht ha.2
  have h2 := mul_le_of_le_one_left ht hd'
  linarith only [h,h1,h2,log_le_sub_one_of_pos (show 0 < 1+δ by positivity)]

theorem loss_bound (ha : UnitProb a) (hd : 0 < δ) (hd' : δ ≤ 1) :
    loss δ a ∈ Set.Icc 0 (lossCap δ) := by
  have hn : UnitProb (1-a) := ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
  unfold loss lossCap
  refine ⟨add_nonneg (joint_nn ha.1 hd.le) (joint_nn hn.1 hd.le),?_⟩
  linarith only [joint_le ha hd hd',joint_le hn hd hd']

theorem lossCap_nn (hd : 0 < δ) (hd' : δ ≤ 1) : 0 ≤ lossCap δ := by
  have h := loss_bound (a:=0) ⟨le_rfl,zero_le_one⟩ hd hd'
  exact h.1.trans h.2

theorem cost_quad {x y : ℝ} (hp : UnitProb p) (hd : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    cost p x y ≤ p*(1-p)*(y-x)^2/δ := by
  let m := avg p x y
  have hm : δ ≤ m := (avg_const p δ).symm.trans_le (avg_mono hp hx hy)
  have hm' := hd.trans_le hm
  have h0 := hd.trans_le hx
  have h1 := hd.trans_le hy
  have bound (z : ℝ) (hz : 0 < z) : m * (z * (log z - log m)) ≤ z * (z-m) := by
    have hh := log_le_sub_one_of_pos (div_pos hz hm')
    rw [log_div hz.ne' hm'.ne'] at hh
    have ht := mul_le_mul_of_nonneg_right hh hm'.le
    rw [sub_mul _ 1,div_mul_cancel₀ _ hm'.ne'] at ht
    linarith only [mul_le_mul_of_nonneg_left ht hz.le]
  have he : cost p x y = (1-p)*(x*(log x-log m)) + p*(y*(log y-log m)) := by
    unfold cost negMulLog m avg;ring
  have hv : p*(1-p)*(y-x)^2 = (1-p)*(x*(x-m)) + p*(y*(y-m)) := by
    unfold m avg; ring
  have hn := mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sq_nonneg (y-x))
  refine le_trans ?_ (div_le_div_of_nonneg_left hn hd hm)
  rw [le_div_iff₀ hm',he,hv]
  linarith only [mul_le_mul_of_nonneg_left (bound x h0) (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left (bound y h1) hp.1]

theorem smooth_add (p δ a b : ℝ) :
    info p a b = dropLoss p δ a b + smooth p δ a b := by
  have he (x y : ℝ) : avg p (x+δ) (y+δ) = avg p x y + δ := by unfold avg;ring
  rw [info_eq]
  unfold dropLoss loss jointH smooth cost
  rw [avg_sub,he,he]
  unfold avg
  ring

theorem dropLoss_nn (hp : UnitProb p) (hd : 0 < δ) (ha : UnitProb a) (hb : UnitProb b) :
    0 ≤ dropLoss p δ a b := by
  have h1 := cost_add hp ha.1 hb.1 hd.le hd.le
  have h2 := cost_add hp (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2) hd.le hd.le
  rw [cost_const] at h1 h2
  have ht := smooth_add p δ a b
  rw [info_eq,smooth] at ht
  linarith only [h1,h2,ht]

theorem smooth_nn (hp : UnitProb p) (hd : 0 < δ) (ha : UnitProb a) (hb : UnitProb b) :
    0 ≤ smooth p δ a b :=
  add_nonneg (cost_nn hp (add_nonneg ha.1 hd.le) (add_nonneg hb.1 hd.le))
    (cost_nn hp (add_nonneg (sub_nonneg.mpr ha.2) hd.le) (add_nonneg (sub_nonneg.mpr hb.2) hd.le))

theorem smooth_le (hp : UnitProb p) (hd : 0 < δ) (ha : UnitProb a) (hb : UnitProb b) :
    smooth p δ a b ≤ 2 * (p*(1-p)*(b-a)^2/δ) := by
  have h1 := cost_quad hp hd (le_add_of_nonneg_left ha.1) (le_add_of_nonneg_left hb.1)
  have h2 := cost_quad hp hd (le_add_of_nonneg_left (sub_nonneg.mpr ha.2))
    (le_add_of_nonneg_left (sub_nonneg.mpr hb.2))
  rw [add_sub_add_right_eq_sub] at h1 h2
  rw [sub_sub_sub_cancel_left,show (a-b)^2=(b-a)^2 by ring] at h2
  unfold smooth
  exact (add_le_add h1 h2).trans_eq (two_mul _).symm

end
end Bethe
