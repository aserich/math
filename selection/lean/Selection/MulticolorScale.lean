module
public import Selection.Multicolor
/-! The strict scale inequality giving the interval below the KS boundary. -/
@[expose] public section
open Real Finset Filter Topology Selection
noncomputable section
namespace Sparse.Potts
variable {q x u v : ℝ}

def slope (q z : ℝ) :=
  (q-1)/q * (log (1+(q-1)*z)-log (1-z))
def curvature (q z : ℝ) :=
  (q-1)/((1-z)*(1+(q-1)*z))

theorem divergence_ct (q : ℝ) : Continuous (divergence q) := by
  exact ((phi_ct.comp (continuous_const.add (continuous_const.mul continuous_id))).add
    (continuous_const.mul (phi_ct.comp (continuous_const.sub continuous_id)))).div_const _

theorem has_slope (hq : 3 ≤ q) (hx : x ∈ Set.Icc (0:ℝ) (1/4)) :
    HasDerivAt (divergence q) (slope q x) x := by
  have hp := Dilute.dphi (show 0 < 1+(q-1)*x by nlinarith [hx.1])
  have hm := Dilute.dphi (show 0 < 1-x by linarith [hx.2])
  have I := hasDerivAt_id' x
  have hd := ((hp.comp x ((I.const_mul (q-1)).const_add 1)).add
    ((hm.comp x (I.const_sub 1)).const_mul (q-1))).div_const q
  convert hd using 1
  · rfl
  unfold slope
  ring

theorem has_curvature (hq : 3 ≤ q) (hx : x ∈ Set.Icc (0:ℝ) (1/4)) :
    HasDerivAt (slope q) (curvature q x) x := by
  have h1 : 0 < 1+(q-1)*x := by nlinarith [hx.1]
  have h2 : 0 < 1-x := by linarith [hx.2]
  have h3 : 0 < q := by linarith
  have I := hasDerivAt_id' x
  have hd := ((((I.const_mul (q-1)).const_add 1).log h1.ne').sub
    ((I.const_sub 1).log h2.ne')).const_mul ((q-1)/q)
  convert hd using 1
  · rfl
  unfold curvature
  field_simp
  ring

theorem curvature_gt (hq : 3 ≤ q) (hu : 0 ≤ u) (hv : v ≤ 1/4) (hlt : u < v) :
    curvature q v < curvature q u := by
  unfold curvature
  have hk : 0 < q-2 - (q-1)*(v+u) := by nlinarith
  exact div_lt_div_of_pos_left (by linarith)
    (mul_pos (by linarith) (by nlinarith))
    (by nlinarith [mul_pos (sub_pos.mpr hlt) hk])

theorem rescale_slope (hq : 3 ≤ q) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Ioc (0:ℝ) (1/4)) : u * slope q x < slope q (u*x) := by
  let f := fun y => slope q (u*y) - u*slope q y
  have D (y) (hy : y ∈ Set.Icc (0:ℝ) x) :
      HasDerivAt f (curvature q (u*y)*(u*1) - u*curvature q y) y :=
    let hy' : y ∈ Set.Icc (0:ℝ) (1/4) := ⟨hy.1,hy.2.trans hx.2⟩
    let hu' : u*y ∈ Set.Icc (0:ℝ) (1/4) :=
      ⟨mul_nonneg hu.1.le hy.1,(mul_le_of_le_one_left hy.1 hu.2.le).trans hy'.2⟩
    ((has_curvature hq hu').comp y ((hasDerivAt_id' y).const_mul u)).sub
      ((has_curvature hq hy').const_mul u)
  have he : f 0 < f x := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun y hy => (D y hy).continuousAt.continuousWithinAt) ?_
      (Set.left_mem_Icc.mpr hx.1.le) (Set.right_mem_Icc.mpr hx.1.le) hx.1
    rw [interior_Icc]
    intro y hy
    rw [(D y ⟨hy.1.le,hy.2.le⟩).deriv,mul_one,mul_comm _ u,sub_pos]
    exact mul_lt_mul_of_pos_left (curvature_gt hq (mul_nonneg hu.1.le hy.1.le)
      (hy.2.le.trans hx.2) (mul_lt_of_lt_one_left hy.1 hu.2)) hu.1
  have h0 : f 0 = 0 := by simp [f,slope]
  rw [h0] at he
  exact sub_pos.mp he

theorem rescale_strict (hq : 3 ≤ q) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Ioc (0:ℝ) (1/4)) : u^2 * divergence q x < divergence q (u*x) := by
  let f := fun y => divergence q (u*y) - u^2*divergence q y
  have hc : Continuous f := ((divergence_ct q).comp (continuous_const.mul continuous_id)).sub
    (continuous_const.mul (divergence_ct q))
  have he : f 0 < f x := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hc.continuousOn ?_
      (Set.left_mem_Icc.mpr hx.1.le) (Set.right_mem_Icc.mpr hx.1.le) hx.1
    rw [interior_Icc]
    intro y hy
    have hy' : y ∈ Set.Icc (0:ℝ) (1/4) := ⟨hy.1.le,hy.2.le.trans hx.2⟩
    have hu' : u*y ∈ Set.Icc (0:ℝ) (1/4) :=
      ⟨mul_nonneg hu.1.le hy.1.le,(mul_le_of_le_one_left hy.1.le hu.2.le).trans hy'.2⟩
    have hd := ((has_slope hq hu').comp y ((hasDerivAt_id' y).const_mul u)).sub
      ((has_slope hq hy').const_mul (u^2))
    rw [show deriv f y = _ from hd.deriv]
    linarith [mul_lt_mul_of_pos_left (rescale_slope hq hu ⟨hy.1,hy'.2⟩) hu.1]
  have h0 : f 0 = 0 := by simp [f,divergence,phi]
  rw [h0] at he
  exact sub_pos.mp he

theorem near_threshold (hq : 3 ≤ q) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ d : ℝ in 𝓝[<] ((u^2)⁻¹), 0 < d ∧ d < (u^2)⁻¹ ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioc (0:ℝ) 1 ∧
      0 < d*r^2/2 * (exp (-(d*r)) * d * divergence q (u^2/4) - divergence q (u/4)) := by
  have hp := hu.1
  have hl := rescale_strict hq hu (x:=u/4)
    ⟨by positivity,by linarith [hu.2]⟩
  rw [← mul_div_assoc,← sq] at hl
  have hh : divergence q (u/4) < (u^2)⁻¹ * divergence q (u^2/4) :=
    (lt_inv_mul_iff₀ (by positivity)).mpr hl
  have hc : Continuous (fun d => d * divergence q (u^2/4)) := continuous_id.mul continuous_const
  filter_upwards [self_mem_nhdsWithin,
    (hc.continuousAt.eventually (lt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds,
    (lt_mem_nhds (show 0 < (u^2)⁻¹ by positivity)).filter_mono nhdsWithin_le_nhds] with d hd h hd'
  refine ⟨hd',hd,?_⟩
  have hr : Continuous (fun r => exp (-(d*r)) * d * divergence q (u^2/4)) := by fun_prop
  have hs : divergence q (u/4) < exp (-(d*0)) * d * divergence q (u^2/4) := by simpa using h
  filter_upwards [near01,(hr.continuousAt.eventually (lt_mem_nhds hs)).filter_mono
    nhdsWithin_le_nhds] with r hx h'
  have hr' := hx.1
  exact ⟨hx,mul_pos (div_pos (mul_pos hd' (sq_pos_of_pos hr')) two_pos) (sub_pos.mpr h')⟩
