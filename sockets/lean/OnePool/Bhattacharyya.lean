module
public import OnePool.Defects

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}

def affinity (p : Bias) := √(1 - mag p ^ 2)
def bh (x : Belief) := av x affinity

theorem af_ct : Continuous affinity :=
  (continuous_const.sub (mag_ct.pow 2)).sqrt

theorem af_eq (p : Bias) : affinity p = 2*√(p false * p true) := by
  have hp : p true + p false = 1 := by simpa using p.one
  unfold affinity
  rw [mag_def,show 1-(p false - p true)^2 = 2^2 * (p false*p true) by
    nlinarith [congrArg (fun z : ℝ => z^2) hp],Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem bh_range (x : Belief) : bh x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(av_mean x).pos af_ct fun _ _ => Real.sqrt_nonneg _,
    (av_mono x af_ct continuous_const fun _ =>
      Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))).trans_eq (av_const _ _)⟩

theorem bh_blank : bh (pureLaw fair) = 1 := by
  rw [bh,av_pure,affinity,mag_zero];norm_num

theorem bh_line (x y : Belief) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    bh (chord fair x y t) = (1-t)*bh x + t*bh y := chord_eval fair _ _ ht af_ct

theorem bh_eval (hL : Chan L a) (p : Bias) :
    bh (out p L) = affinity p * L (fun v => √(v false * v true)) := by
  have hc : Continuous (fun v : Bool → ℝ => √(v false * v true)) :=
    by fun_prop
  rw [bh,hL.out_test p af_ct,← hL.left _ hc]
  apply Supports.eq hL.supp hL.toRules (wt_ct _ _ af_ct) (continuous_const.mul hc)
  intro v hv
  have hv' := box_nn hv
  let u := (p : Bool → ℝ) * v
  have hu : 0 ≤ u := mul_nonneg p.nn hv'
  rw [weighted_eq p affinity hu,af_eq,af_eq]
  have hw : total u * √(posterior p u false * posterior p u true) = √(u false * u true) := by
    have he : u false * u true = (total u)^2 * (posterior p u false * posterior p u true) := by
      conv_lhs => rw [← post_mul p hu false,← post_mul p hu true]
      ring
    rw [he, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (total_nn hu)]
  rw [mul_left_comm _ (2:ℝ),hw]
  rw [show u false * u true = (p false * p true) * (v false * v true) by
    simp only [u,Pi.mul_apply]; ring,
    Real.sqrt_mul (mul_nonneg (p.nn _) (p.nn _)),← mul_assoc]
  rfl

theorem bh_both (hL : Chan L a) (hK : Chan K b) :
    bh (out fair (L ⋆ₛ K)) = bh (out fair L) * bh (out fair K) := by
  have he : affinity fair = 1 := by simp [affinity]
  rw [bh_eval (hL.both hK),bh_eval hL,bh_eval hK,he,one_mul,one_mul,one_mul]
  let g (v : Bool → ℝ) := √(v false * v true)
  have hc : Continuous g := by unfold g; fun_prop
  rw [← hL.right _ hc]
  refine Supports.eq hL.supp hL.toRules
    (hK.vary (f:=fun v w => g (v*w)) (hc.comp (continuous_fst.mul continuous_snd)))
    (hc.mul continuous_const) ?_
  intro v hv
  rw [← hK.left _ hc]
  refine congrArg K (funext fun w => ?_)
  simp only [g,Pi.mul_apply]
  rw [show v false * w false * (v true * w true) =
      (v false * v true) * (w false * w true) by ring,
    Real.sqrt_mul (mul_nonneg (box_nn hv _) (box_nn hv _))]

theorem fair_likelihood (p : Bias) (s : Bool) :
    (fair : Bool → ℝ) * (fun c => 1 + bit s * (bit c * mag p)) =
      ((if s then permute OnePool.flip p else p : Bias) : Bool → ℝ) := by
  have hp : p true + p false = 1 := by simpa using p.one
  ext i
  have h : fair i = 1/2 := by
    change (Fintype.card Bool:ℝ)⁻¹ = _;norm_num
  rw [Pi.mul_apply,h,mag_def]
  have hf (a) : permute OnePool.flip p a = p (!a) := rfl
  cases i <;> cases s <;> simp [bit,hf] <;> linarith

theorem even_channel (x : Belief) {f : Bias → ℝ} (hc : Continuous f)
    (he : ∀ p, f (permute OnePool.flip p) = f p) : av (out fair (send 1 x)) f = av x f := by
  rw [(send_chan 1 x).out_test fair hc,send,message_soft (mem_univ _)]
  have hw (p : Bias) :
      OnePool.soft (mag p) (fun v => weighted fair f ((fair : Bool → ℝ)*v)) = f p := by
    rw [OnePool.soft,fair_E,fair_likelihood,fair_likelihood]
    simp only [ite_true,Bool.false_eq_true,ite_false,weighted_dist,he];ring
  have hi : (univ : Finset (Fin (1+1))).erase 0 = {1} := by decide
  simp only [hi,prediction,prod_singleton,hw]
  change av x (fun _ => av x f) = _
  rw [av_const]

theorem bh_single (x : Belief) : bh (out fair (send 1 x)) = bh x :=
  even_channel x af_ct fun p => by simp [affinity,flip_mag]

theorem moments_single (x : Belief) (i : ℕ) :
    m₂ (out fair (send 1 x)) i = m₂ x i :=
  even_channel x (mon_ct i) fun p => by rw [flip_mag,mon,mon,pow_mul,neg_sq,pow_mul]
end Stability
end Codes.Density
