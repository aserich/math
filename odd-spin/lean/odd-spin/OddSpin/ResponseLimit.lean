module
public import OddSpin.CommonStar

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Passing the uniform response estimate to the closure
Separate the small exceptional set in the old *pair* law. It cannot
be discarded under conditioning on a prescribed tree.
-/
open Moment Set
variable {x y z w : Box forest} {u v : ℕ → Box forest} {a b c δ : ℝ}

lemma probe_lip (hx : Cube x) (hy : Cube y) (i : ℕ)
    {V : Shape → ℝ} (hv : Test V) (hw : ∀ T, |V T| ≤ 1) :
    |probe i V x - probe i V y| ≤ distAt x y i := by
  rw [raw_dist hx hy,probe,probe,pairU,pairU,
    ←integral_sub ((hv.mul (raw_test hx _)).int _) ((hv.mul (raw_test hy _)).int _)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((hv.mul (raw_test hx _)).sub' (hv.mul (raw_test hy _)) |>.abs.int _)
    (((raw_test hx _).sub' (raw_test hy _)).abs.int _)
  intro T
  dsimp only
  rw [←mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw _)

lemma probe_limit (hu : ∀ n, Cube (u n)) (hx : Cube x) (h : Approaches u x)
    (i : ℕ) {V : Shape → ℝ} (hv : Test V) (hw : ∀ T, |V T| ≤ 1) :
    Tendsto (fun n => probe i V (u n)) atTop (𝓝 (probe i V x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (h i)
  rw [Real.dist_eq]
  exact probe_lip (hu n) hx i hv hw

lemma over_small (hx : Cube x) (hy : Cube y) (hz : Cube z) (hw : Cube w)
    (h : closeAt x y 0 δ) :
    overflow δ (pair z) (pair w) ≤ distAt z x 0 + distAt w y 0 := by
  have hi := ((pair_test hz).sub' (pair_test hx)).abs.int Replica.unit
  have hj := ((pair_test hw).sub' (pair_test hy)).abs.int Replica.unit
  apply le_trans _ (integral_add hi hj).le
  apply integral_mono_ae (((pair_test hz).overflow (pair_test hw) δ).int _) (hi.add hj)
  change ∀ᵐ t ∂Replica.unit, |pair x t-pair y t| ≤ δ at h
  filter_upwards [h] with t ht
  refine max_le ?_ (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have h₁ := abs_sub_le (pair z t) (pair x t) (pair w t)
  have h₂ := abs_sub_le (pair x t) (pair y t) (pair w t)
  rw [abs_sub_comm (pair y t) (pair w t)] at h₂
  simp only [Pi.add_apply]
  linarith

theorem closed_uniform (hc : 0≤c) (ha : Tiny a) (hb : Tiny b) (hx : x ∈ domain)
    (hy : y ∈ domain) (hδ : 0≤δ) (h : closeAt x y 0 δ) (i : ℕ) :
    closeAt (R c a x) (R c b y) i (allowance c a b δ i) := by
  apply probe_uniform (mark hc ha hx).1 (mark hc hb hy).1
  intro V hV hw
  obtain ⟨M,hM,X,Y,hx',hy'⟩ := simultaneous hx hy
  have hl := ((solution_graph hc ha hx).on_mesh hc hM hx').2
  have hr := ((solution_graph hc hb hy).on_mesh hc hM hy').2
  have hv := ((probe_limit (fun _ => reply_cube ..) (mark hc ha hx).1 hl i hV hw).sub
    (probe_limit (fun _ => reply_cube ..) (mark hc hb hy).1 hr i hV hw)).abs
  have h₀ := (hx' 0).add (hy' 0)
  rw [zero_add] at h₀
  have hg := (h₀.const_mul (c*(2^degree i*64))).const_add (allowance c a b δ i * radius (degree i) V)
  rw [mul_zero,add_zero] at hg
  apply le_of_tendsto_of_tendsto hv hg
  refine Eventually.of_forall fun n => ?_
  apply (compare_old (hM n) hc hb ha (Y n) (X n) i hV hw hδ).trans
  have ho := over_small hx.1 hy.1 (vec_cube (X n)) (vec_cube (Y n)) h
  dsimp only
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left ho (by positivity : 0≤ c*(2^degree i*64))]

set_option maxHeartbeats 700000 in
theorem near_thermal (hc : 0<c) (ha : Tiny a) (hx : x ∈ domain)
    {m : Heat.Coeff} (hm : m.val ∈ Ioo (0:ℝ) 1) (q : Heat.Coeff)
    (hδ : 0≤δ) (h : Near x m q.val δ) (i : ℕ) :
    ∀ᵐ T ∂law (degree i),
      |Tree.raw (R c a x) (degree i) T -
        treeProduct m (normalPower m (c*q.val)) (degree i) T| ≤ allowance c a 0 δ i := by
  have h₁ (n : ℕ) : ∀ᵐ T ∂law (degree i), Low c (amp c n) n →
      |Tree.raw (R c a x) (degree i) T - returnAt c m q i T n| ≤
        allowance c a (amp c n) (δ+2*amp c n^2) i := by
    by_cases hn : Low c (amp c n) n
    · let z : Record := ⟨[m.val],⟨hm.1,hm.2.le,trivial⟩,beacon m (amp c n) q⟩
      have he : closeAt x z.box 0 (δ+2*amp c n^2) := by
        change ∀ᵐ t ∂Replica.unit, |pair x t - pair (vec (beacon m (amp c n) q)) t| ≤ _
        filter_upwards [h,beacon_close hm hn.1 q] with t ht ht'
        apply (abs_sub_le _ (Replica.plateau m q.val t) _).trans
        rw [abs_sub_comm _ (pair (vec (beacon m (amp c n) q)) t)]
        exact add_le_add ht ht'
      have h₂ := closed_uniform hc.le ha hn.1 hx z.mem (by positivity) he i
      have h₃ := ae_of_ae_map (view_law i).measurable.aemeasurable
        (p:=fun t => |R c a x i t-R c (amp c n) z.box i t| ≤ _)
        (by rw [(view_law i).map_eq]; exact h₂)
      filter_upwards [h₃,same_raw (record_out hc.le hn.1 z) i] with T ht he
      intro _
      rw [returnAt,dite_eq_left hn,← show Tree.raw (R c (amp c n) z.box) (degree i) T =
        Tree.raw (reply c hn.1 _) (degree i) T from he]
      simpa only [raw_at] using ht
    exact Eventually.of_forall fun _ hh => False.elim (hn hh)
  have ht : Tendsto (fun n => allowance c a (amp c n) (δ+2*amp c n^2) i) atTop
      (𝓝 (allowance c a 0 δ i)) := by
    have hh := amp_limit c
    have hg : Continuous (fun r => allowance c a r (δ+2*r^2) i) := by
      unfold allowance; fun_prop
    simpa [Function.comp_def] using (hg.tendsto 0).comp hh
  filter_upwards [ae_all_iff.mpr h₁,good_ae (degree i)] with T hT hv
  apply le_of_tendsto_of_tendsto ((thermal_limit hc hm q i hv).const_sub _).abs ht
  exact (amp_low hc).mono fun n hn => hT n hn


end
end OddSpin.Layer
