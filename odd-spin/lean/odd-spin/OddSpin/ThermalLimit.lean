module
public import OddSpin.SingleHeight

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The finite-dimensional distributions of the Gaussian response -/
open Set Real Heat OneStep
variable {a m v c : ℝ} {k : ℕ} {T : Shape}

/-- A signed thermal moment. At odd powers the two signs cancel. -/
def normalPower (m v : ℝ) (j : ℕ) :=
  (∫ z, Heat.obs m j z ∂normal v) / Z m v

lemma normalPower_even (m v : ℝ) (j : ℕ) :
    normalPower m v (2*j) = gaussianMoment m v j := rfl

lemma normalPower_odd (m v : ℝ) {j : ℕ} (hj : Odd j) :
    normalPower m v j = 0 := by
  have he : (normal v).map (fun x => -x) = normal v := by
    simp [normal,ProbabilityTheory.gaussianReal_map_neg]
  have hg : (∫ z, Heat.obs m j (-z) ∂normal v) = ∫ z, Heat.obs m j z ∂normal v :=
    (integral_map_of_stronglyMeasurable (f:=Heat.obs m j) (by fun_prop)
      (obs_eg m j).cont.stronglyMeasurable).symm.trans (by rw [he])
  simp only [Heat.obs,tiltWeight,tanh_neg,cosh_neg,hj.neg_pow,mul_neg,integral_neg] at hg
  unfold normalPower Heat.obs tiltWeight
  exact div_eq_zero_iff.mpr (Or.inl (by linarith))

lemma step_limit (c : ℝ) (q : Coeff) :
    Tendsto (fun n => stepSize (amp c n) q) atTop (𝓝 0) := by
  simpa only [stepSize,zero_mul] using (amp_limit c).mul_const (√q.val)

lemma normal_limit (hc : 0<c) (m q : Coeff) (j : ℕ) :
    Tendsto (fun n => walk (stepSize (amp c n) q) (Heat.obs m j) n 0) atTop
      (𝓝 (∫ z, Heat.obs m j z ∂normal (c*q.val))) := by
  obtain ⟨C,hC⟩ := obs_clt m j (c*q.val)
  have he : H (c*q.val) (Heat.obs m j) 0 = ∫ z, Heat.obs m j z ∂normal (c*q.val) := by
    rw [H_eq (mul_nonneg hc.le q.property.1) (obs_eg m j).cont]
    simp
  rw [←he]
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (by simpa only [mul_zero] using (step_limit c q).const_mul C :
      Tendsto (fun n => C*stepSize (amp c n) q) atTop (𝓝 0))
  filter_upwards [amp_low hc] with n hn
  have hi := stepSize_small hn.1 q
  rw [dist_eq]
  exact hC n _ ⟨hi.1,hi.2.trans hn.1.open.2.le⟩ (stepSize_id hn.2 q)

lemma act_limit (hc : 0<c) (m q : Coeff) (j : ℕ) :
    Tendsto (fun n => act m (stepSize (amp c n) q) n j) atTop
      (𝓝 (normalPower m (c*q.val) j)) := by
  have hz : (∫ z, Heat.obs m 0 z ∂normal (c*q.val)) = Z m (c*q.val) := by
    simp [Heat.obs,Z]
  have hp := Heat.norm_pos m (c*q.val)
  rw [Heat.norm_eq (mul_nonneg hc.le q.property.1)] at hp
  have h := normal_limit hc m q 0
  rw [hz] at h
  exact (normal_limit hc m q j).div h hp.ne'

open Classical in
def fixedCount (c : ℝ) (m q : Coeff) (k : ℕ) (T : Shape) (n : ℕ) :=
  if h : Low c (amp c n) n then
    moment (posterior (copiesOf h.1 (beacon m (amp c n) q) n)) sign k T else 0

lemma fixed_limit (hc : 0<c) (m q : Coeff) (hk : 0<k) (ht : Good k T) :
    Tendsto (fixedCount c m q k T) atTop
      (𝓝 (treeProduct m (normalPower m (c*q.val)) k T)) := by
  have h := tendsto_finsetProd (parts T m (Finset.range k))
    (f:=fun A n => act m (stepSize (amp c n) q) n A.card) (fun A _ => act_limit hc m q A.card)
  apply h.congr'
  filter_upwards [amp_low hc] with n hn
  rw [fixedCount,dite_eq_left hn,beacon_response _ _ _ _ hk ht]
  rfl

open Classical in
def returnAt (c : ℝ) (m q : Coeff) (i : ℕ) (T : Shape) (n : ℕ) :=
  if h : Low c (amp c n) n then
    Tree.raw (reply c h.1 (beacon m (amp c n) q)) (degree i) T else 0

lemma raw_return (c : ℝ) (ha : Tiny a) {ms : List ℝ}
    (y : Mark ms) (i : ℕ) (ht : Valid (degree i) T) :
    Tree.raw (reply c ha y) (degree i) T =
    ∫ j, moment (posterior (copiesOf ha y j)) sign (degree i) T
      ∂ProbabilityTheory.poissonMeasure (intensity c a) := by
  rw [reply,expected_raw]
  exact integral_congr_ae (Eventually.of_forall fun n => coord_raw _ _ _ ht)

theorem thermal_limit (hc : 0<c) {m : Coeff} (hm : m.val ∈ Ioo (0:ℝ) 1)
    (q : Coeff) (i : ℕ) (ht : Good (degree i) T) :
    Tendsto (returnAt c m q i T) atTop
      (𝓝 (treeProduct m (normalPower m (c*q.val)) (degree i) T)) := by
  have h₀ : 0 < degree i := by unfold degree; omega
  have ho : ordered [m.val] := ⟨hm.1,hm.2.le,trivial⟩
  have hz : Tendsto (fun n => dist (returnAt c m q i T n) (fixedCount c m q (degree i) T n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
      (by simpa only [mul_zero] using (amp_limit c).const_mul ((2:ℝ)^degree i*128*√c) :
      Tendsto (fun n => (2:ℝ)^degree i*128*√c*amp c n) atTop (𝓝 0))
    filter_upwards [amp_low hc] with n hn
    rw [dist_eq,returnAt,fixedCount,dite_eq_left hn,dite_eq_left hn,raw_return _ _ _ _ ht.1]
    exact (dePoisson_post ho hn.1 _ (hn.eq hc.le) h₀ ht).trans_eq (by
      rw [show (2:ℝ)^degree i*128*amp c n^2*√n =
        (2:ℝ)^degree i*128*(amp c n^2*√n) by ring,hn.fluctuations]; ring)
  have hf := tendsto_iff_dist_tendsto_zero.mp (fixed_limit hc m q h₀ ht)
  have he := hz.add hf
  rw [zero_add] at he
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => dist_triangle _ _ _) he)


end
end OddSpin.Layer
