module
public import Selection.BinarySymmetry

/-! Strict contraction for a binary fixed point up to and including KS. -/
@[expose] public section
open Real Finset Filter Topology MeasureTheory
noncomputable section
namespace Selection.Dilute
variable {x a t : ℝ} {μ : Trial Bool}

theorem tilt_strict (ha : a ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    tilt (a*x) < a*tilt x := by
  let f := fun y => a*tilt y - tilt (a*y)
  have D (y) (hy : y ∈ Set.Icc (0:ℝ) x) :
      HasDerivAt f (a*(1/(1-y^2)) - 1/(1-(a*y)^2)*(a*1)) y :=
    let hy' : y ∈ Set.Ico (0:ℝ) 1 := ⟨hy.1,hy.2.trans_lt hx.2⟩
    ((dtilt hy').const_mul a).sub
      ((dtilt (scaled ⟨ha.1.le,ha.2.le⟩ hy')).comp y ((hasDerivAt_id' y).const_mul a))
  have hh : f 0 < f x := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun y hy => (D y hy).continuousAt.continuousWithinAt) ?_
      (Set.left_mem_Icc.mpr hx.1.le) (Set.right_mem_Icc.mpr hx.1.le) hx.1
    rw [interior_Icc]
    intro y hy
    rw [(D y ⟨hy.1.le,hy.2.le⟩).deriv,mul_one,mul_comm _ a,sub_pos]
    have hy' := hy.2.trans hx.2
    have ha' := mul_lt_of_lt_one_left hy.1 ha.2
    have hp := mul_pos ha.1 hy.1
    exact mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt
      (by nlinarith [hy.1]) (by nlinarith)) ha.1
  simpa [f,tilt,sub_pos] using hh

theorem binary_strict (ha : |a| ∈ Set.Ioo (0:ℝ) 1) (hx : |x| ≤ 1) (hz : x ≠ 0) :
    binary (a*x) < a^2 * binary x := by
  rw [← binary_abs (a*x), abs_mul,← binary_abs x,← sq_abs a]
  let f := fun y => |a|^2 * binary y - binary (|a| * y)
  have hp := abs_pos.mpr hz
  have hh : f 0 < f |x| := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 |x|)
      ((continuous_const.mul binary_ct).sub
        (binary_ct.comp (continuous_const.mul continuous_id))).continuousOn ?_
      (Set.left_mem_Icc.mpr hp.le) (Set.right_mem_Icc.mpr hp.le) hp
    rw [interior_Icc]
    intro y hy
    have hy' : y ∈ Set.Ico (0:ℝ) 1 := ⟨hy.1.le,hy.2.trans_le hx⟩
    have hd := ((dbinary hy').const_mul (|a|^2)).sub
      ((dbinary (scaled ⟨ha.1.le,ha.2.le⟩ hy')).comp y ((hasDerivAt_id' y).const_mul |a|))
    change 0 < deriv f y
    rw [show deriv f y = _ from hd.deriv]
    nlinarith [mul_lt_mul_of_pos_left (tilt_strict ha ⟨hy.1,hy'.2⟩) ha.1]
  have h0 : f 0 = 0 := by norm_num [f,binary,phi]
  rw [h0] at hh
  exact sub_pos.mp hh

theorem exact_incoming (a t : ℝ) (μ : Trial Bool) :
    known prior (messages t (W a) μ) = 2*t * av μ (fun p => binary (a*mag p)) := by
  have h (x : Bool) : Continuous (fun p : Dist Bool => phi (mark a (mag p) x)) :=
    phi_ct.comp ((continuous_apply x).comp ((mark_ct a).comp mag_ct))
  have eq (p : Dist Bool) :
      prior.E (fun x => phi (mark a (mag p) x)) = binary (a*mag p) := by
    norm_num [binary,Dist.E,Fintype.sum_bool,mark,fair]
    ring
  simp only [known,incoming,Dist.left]
  rw [← (av_rules μ).average prior h]
  simp only [eq]

theorem fixed_trivial (ha : |a| ∈ Set.Ioo (0:ℝ) 1) (ht : 0 < t)
    (hs : 2*t*a^2 ≤ 1) (hf : Fixed prior (W a) t μ) : μ = pureLaw prior := by
  have he := (fixed_iff (bounded ha.2.le) (by norm_num) ht.le).mp hf
  rw [response,zero_add] at he
  have r := messages_valid (by norm_num) (bounded ha.2.le) ht.le μ
  have hc := r.cloud_entropy prior
  rw [he,exact_incoming] at hc
  have hd : av μ D = entropy prior - av μ entropy := by
    unfold D
    rw [av_sub μ continuous_const entropy_ct,av_const]
  have hn : 0 ≤ av μ D :=
    (av_const μ 0).symm.trans_le (av_mono μ continuous_const D_ct D_nn)
  let f := fun p => a^2 * D p - binary (a*mag p)
  have hp (p) : 0 ≤ f p := by
    unfold f
    rw [D_formula]
    exact sub_nonneg.mpr (binary_scale ha.2.le (mag_mem p))
  have hd' : Continuous (fun p => a^2 * D p) := continuous_const.mul D_ct
  have hb : Continuous (fun p => binary (a * mag p)) := binary_ct.comp (continuous_const.mul mag_ct)
  have hz : av μ f = 0 := by
    apply le_antisymm _ ((av_const μ 0).symm.trans_le (av_mono μ continuous_const (hd'.sub hb) hp))
    change av μ (fun p => a^2 * D p - binary (a * mag p)) ≤ 0
    rw [av_sub μ hd' hb,av_left]
    apply nonpos_of_mul_nonpos_right _ (show 0 < 2*t by positivity)
    linarith [mul_le_mul_of_nonneg_right hs hn,r.cost_nn prior]
  have heq : ∀ᵐ p ∂(μ : Measure (Dist Bool)), f p = 0 :=
    (integral_eq_zero_iff_of_nonneg hp ((hd'.sub hb).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).mp hz
  apply av_ext
  intro g _
  rw [av_pure,← av_const μ (g prior)]
  apply integral_congr_ae
  filter_upwards [heq] with p h
  have hp : mag p = 0 := by
    by_contra hn
    have hh := binary_strict ha (mag_mem p) hn
    unfold f at h
    rw [D_formula] at h
    linarith
  have hp' : p = prior := by
    unfold mag at hp
    apply Dist.ext
    intro i
    rw [fair]
    cases i <;> linarith [total_one p]
  exact congrArg g hp'
