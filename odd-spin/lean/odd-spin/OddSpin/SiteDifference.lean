module
public import OddSpin.ProbeUniform

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Dimension-free modulus for the error in the one-site value -/
open Set Moment
open Join (Rates Counts pressure cutRate jump left right curve drift)
variable {ms : List ℝ} {a b c t C : ℝ}
  {x y z w : Box forest}

lemma slot_diff (hx : Cube x) (hy : Cube y) (hz : Cube z) (hw : Cube w)
    (h : closeAt z w 0 C) :
    |slotProd (x-y) z 0-slotProd (x-y) w 0| ≤ distAt x y 0 * C := by
  have h₁ := ((hx.sub hy).prod hz).int 0
  have h₂ := ((hx.sub hy).prod hw).int 0
  simp only [Pi.mul_def] at h₁ h₂
  simp only [slotProd,←integral_sub h₁ h₂,distAt,←integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (h₁.sub h₂).abs ((((hx.sub hy).int 0).abs).mul_const _)
  filter_upwards [h] with u hu
  simp only [Pi.sub_apply,←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

def errCoeff (c : ℝ) := c/2*(32768*c+1)

lemma grad_difference (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (hb : Tiny b)
    (y z : Mark ms) (ht : t ∈ Ioo (0:ℝ) 1) :
    |drift (intensity c a) (intensity c a) (profits ha ha y z) t -
     drift (intensity c b) (intensity c b) (profits hb hb y z) t| ≤
     errCoeff c*(a^2+b^2)*(distAt (vec z) (vec y) 0+high (vec z) (vec y)) := by
  rw [grad_mid ho hc,grad_mid ho hc,(mixture_posterior c ha ht y z).dot_eq,
    (mixture_posterior c hb ht y z).dot_eq,dot_comm a,dot_comm b,←mul_sub,abs_mul,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ c/2)]
  have hz := vec_cube z
  have hy := vec_cube y
  have hu := reply_cube c ha (mixture ht y z)
  have hv := reply_cube c hb (mixture ht y z)
  have h₁ := rest_diff ha.tail hz hy hu
  have h₂ := rest_diff hb.tail hz hy hv
  have h₃ := slot_diff hz hy hu hv (uniform_self ho hc ha hb _)
  unfold Moment.rest at h₁ h₂
  have hr : |dot a (vec z - vec y) (reply c ha (mixture ht y z)) -
      dot b (vec z - vec y) (reply c hb (mixture ht y z))| ≤
      (32768*c+1)*(a^2+b^2)*(distAt (vec z) (vec y) 0+high (vec z) (vec y)) := by
    have hn : 0 ≤ (a^2+b^2)*distAt (vec z) (vec y) 0 :=
      mul_nonneg (by positivity) (dist_ge ..)
    have he := mul_nonneg (show 0 ≤ c*(a^2+b^2) by positivity) (high_ge (vec z) (vec y))
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁,h₂,h₃,hn,he]
  simpa only [errCoeff,mul_assoc] using
    mul_le_mul_of_nonneg_left hr (by positivity : 0≤c/2)

theorem cost_difference (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (hb : Tiny b)
    (y z : Mark ms) :
    |(value c ha z - value c hb z) - (value c ha y-value c hb y)| ≤
      errCoeff c*(a^2+b^2)*(distAt (vec z) (vec y) 0+high (vec z) (vec y)) := by
  let g (u : ℝ) := curve (intensity c a) (intensity c a) (profits ha ha y z) u -
    curve (intensity c b) (intensity c b) (profits hb hb y z) u
  let g' (u : ℝ) := drift (intensity c a) (intensity c a) (profits ha ha y z) u -
    drift (intensity c b) (intensity c b) (profits hb hb y z) u
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivWithinAt g (g' s) (Icc 0 1) s :=
    ((profits_lips ho ha ha y z).deriv _ _ hs).sub ((profits_lips ho hb hb y z).deriv _ _ hs)
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun _ hi => (hd _ hi).continuousWithinAt)
    (fun _ hi => (hd _ (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2))
  simp only [g,curve_first,curve_last,sub_zero,div_one] at h
  rw [←h]
  exact grad_difference ho hc ha hb y z ht


end
end OddSpin.Layer
