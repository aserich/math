module
public import OddSpin.CommonStar

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-!
## The original summable weights in the L¹ gradient estimate

The proof of stability only needs a modulus with a fixed geometric
envelope. Here we retain the actual factors 2a^(k−2)/k throughout.
-/

open Set Moment
open Join (drift curve)
variable {x y z u v : Box forest} {a b c t : ℝ} {ms : List ℝ}

/-- Twice the remainder sum in (10.7), over the even k ≥ 4. -/
def weightedTail (a : ℝ) (x y : Box forest) :=
  ∑' i : ℕ, Moment.weight a (i+1) * distAt x y (i+1)

lemma weighted_nn (a : ℝ) (x y : Box forest) : 0 ≤ weightedTail a x y :=
  tsum_nonneg fun _ => mul_nonneg (Moment.weight_nonneg _ _) (dist_ge ..)

lemma tail_diff (ha : Tiny a) (hx : Cube x) (hy : Cube y) (hz : Cube z) :
    |Moment.rest a (x-y) z| ≤ weightedTail a x y := by
  rw [rest_eq ha.tail (hx.sub hy) hz,weightedTail,←Real.norm_eq_abs]
  have hi := (summable_nat_add_iff 1).mpr (dot_sum ha.open (hx.sub hy) hz)
  have ht := ((summable_nat_add_iff 1).mpr (summable_weight ha.open)).mul_right (1+1)
  have hs : Summable (fun i : ℕ => Moment.weight a (i+1) * distAt x y (i+1)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (Moment.weight_nonneg _ _) (dist_ge ..))
      (fun i => mul_le_mul_of_nonneg_left (dist_bound hx hy _) (Moment.weight_nonneg _ _)) ht
  refine (norm_tsum_le_tsum_norm hi.norm).trans (hi.norm.tsum_le_tsum (fun i => ?_) hs)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Moment.weight_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (by simpa using slot_mul hx hy hz (i+1))
    (Moment.weight_nonneg _ _)

lemma grad_exact (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (hb : Tiny b)
    (y z : Mark ms) (ht : t ∈ Ioo (0:ℝ) 1) :
    |drift (intensity c a) (intensity c a) (profits ha ha y z) t -
     drift (intensity c b) (intensity c b) (profits hb hb y z) t| ≤
      c/2*(weightedTail a (vec z) (vec y) + b^2*high (vec z) (vec y) +
        distAt (vec z) (vec y) 0*(c*32768*(a^2+b^2))) := by
  rw [grad_mid ho hc,grad_mid ho hc,(mixture_posterior c ha ht y z).dot_eq,
    (mixture_posterior c hb ht y z).dot_eq,dot_comm a,dot_comm b,←mul_sub,abs_mul,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ c/2)]
  have hz := vec_cube z
  have hy := vec_cube y
  have hu := reply_cube c ha (mixture ht y z)
  have hv := reply_cube c hb (mixture ht y z)
  have h₁ := tail_diff ha hz hy hu
  have h₂ := rest_diff hb.tail hz hy hv
  have h₃ := slot_diff hz hy hu hv (uniform_self ho hc ha hb _)
  unfold Moment.rest at h₁ h₂
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

lemma compare_exact (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (hb : Tiny b)
    (y z : Mark ms) :
    |(value c ha z - value c hb z) - (value c ha y-value c hb y)| ≤
      c/2*(weightedTail a (vec z) (vec y) + b^2*high (vec z) (vec y) +
        distAt (vec z) (vec y) 0*(c*32768*(a^2+b^2))) := by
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
  exact grad_exact ho hc ha hb y z ht

lemma finite_gradient (ho : ordered ms) (hc : 0<c) (ha : Tiny a) (y z : Mark ms) :
    |(value c ha z - gaussian c z) - (value c ha y - gaussian c y)| ≤
      c/2*(weightedTail a (vec z) (vec y) + distAt (vec z) (vec y) 0*(c*32768*a^2)) := by
  have h := ((tendsto_const_nhds (x:=value c ha z) |>.sub (small_limit ho hc z)).sub
    (tendsto_const_nhds (x:=value c ha y) |>.sub (small_limit ho hc y))).abs
  have hl := (amp_limit c).pow 2
  have hg := ((((hl.mul_const (high (vec z) (vec y))).const_add
    (weightedTail a (vec z) (vec y))).add
      (((hl.const_add (a^2)).const_mul (c*32768)).const_mul (distAt (vec z) (vec y) 0))).const_mul (c/2))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero] at hg
  apply le_of_tendsto_of_tendsto h hg
  filter_upwards [amp_low hc] with n hn
  rw [fromMesh,fromMesh,dite_eq_left hn,dite_eq_left hn]
  exact compare_exact ho hc.le ha hn.1 y z


lemma weight_limit {u v : ℕ → Box forest} (ha : Tiny a)
    (hu : ∀ n, Cube (u n)) (hv : ∀ n, Cube (v n)) (hx : Cube x) (hy : Cube y)
    (h : Approaches u x) (g : Approaches v y) :
    Tendsto (fun n => weightedTail a (u n) (v n)) atTop (𝓝 (weightedTail a x y)) := by
  apply tendsto_tsum_of_dominated_convergence
    (((summable_nat_add_iff 1).mpr (summable_weight ha.open)).mul_right (1+1))
  · intro i; exact (dist_limit hu hv hx hy h g (i+1)).const_mul _
  refine Eventually.of_forall fun n i => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Moment.weight_nonneg _ _) (dist_ge ..))]
  exact mul_le_mul_of_nonneg_left (dist_bound (hu n) (hv n) _) (Moment.weight_nonneg _ _)

theorem weighted_gradient (hc : 0<c) (ha : Tiny a) (hx : x ∈ domain) (hy : y ∈ domain) :
    |remSite c (S c a) x - remSite c (S c a) y| ≤
      c/2*(weightedTail a x y + distAt x y 0*(c*32768*a^2)) := by
  obtain ⟨M,hM,X,Y,hx',hy'⟩ := simultaneous hx hy
  let u (n : ℕ) : Record := ⟨_,hM n,X n⟩
  let v (n : ℕ) : Record := ⟨_,hM n,Y n⟩
  have ht := weight_limit ha (fun n => (u n).cube) (fun n => (v n).cube) hx.1 hy.1 hx' hy'
  have hg := dist_limit (fun n => (u n).cube) (fun n => (v n).cube) hx.1 hy.1 hx' hy' 0
  apply le_of_tendsto_of_tendsto
    ((thermal_cost_limit hc.le ha (fun n => (u n).mem) hx hx').sub
      (thermal_cost_limit hc.le ha (fun n => (v n).mem) hy hy')).abs
    ((ht.add (hg.mul_const (c*32768*a^2))).const_mul (c/2))
  refine Eventually.of_forall fun n => ?_
  dsimp only [remSite]
  rw [record_site hc.le ha,record_site hc.le ha]
  exact finite_gradient (hM n) hc ha (Y n) (X n)

end
end OddSpin.Layer
