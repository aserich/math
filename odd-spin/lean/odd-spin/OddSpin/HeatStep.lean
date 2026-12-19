module

public import OddSpin.StepBounds

@[expose] public section
open Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-! # The backward Gaussian recursion as a semigroup at fixed coefficient -/

abbrev Coeff := Set.Icc (0 : ℝ) 1

namespace Leaf

variable (l : Leaf)

@[ext] theorem ext {l r : Leaf} (h : ∀ z, l.F z = r.F z) : l = r := by
  have hu : l.u = r.u := funext fun z => (l.dF z).unique (by rw [funext h]; exact r.dF z)
  have hv : l.v = r.v := funext fun z => (l.du z).unique (by rw [hu]; exact r.du z)
  have hw : l.w = r.w := funext fun z => (l.dv z).unique (by rw [hv]; exact r.dv z)
  have he := funext h
  cases l; cases r
  simp only at he hu hv hw
  subst_vars
  rfl

section
variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {y : Y}
  (m : ℝ) {v x : Y → ℝ} (hv : ContinuousAt v y) (hx : ContinuousAt x y)

include hv hx

lemma ck0 : ContinuousAt (fun z => l.k0 m (v z) (x z)) y := H_cont_at (l.egwt m) hv hx
lemma ck1 : ContinuousAt (fun z => l.k1 m (v z) (x z)) y := H_cont_at (l.eg1 m) hv hx
lemma ck2 : ContinuousAt (fun z => l.k2 m (v z) (x z)) y := H_cont_at (l.eg2 m) hv hx
lemma ck3 : ContinuousAt (fun z => l.k3 m (v z) (x z)) y := H_cont_at (l.eg3 m) hv hx

lemma c_value : ContinuousAt (fun z => l.value m (v z) (x z)) y := by
  by_cases h : m = 0
  · simpa only [value,h,ite_true] using H_cont_at l.egF hv hx
  simp only [value,ite_eq_right h]
  exact ((l.ck0 m hv hx).log (l.k0_pos _ _ _).ne').div_const _

lemma c_gain : ContinuousAt (fun z => l.gain m (v z) (x z)) y :=
  (l.ck1 m hv hx).div (l.ck0 m hv hx) (l.k0_pos _ _ _).ne'

lemma c_ratio : ContinuousAt (fun z => l.ratio m (v z) (x z)) y :=
  (l.ck2 m hv hx).div (l.ck0 m hv hx) (l.k0_pos _ _ _).ne'

lemma c_susc : ContinuousAt (fun z => l.susc m (v z) (x z)) y :=
  (l.c_ratio m hv hx).sub (continuousAt_const.mul ((l.c_gain m hv hx).pow 2))

lemma c_cubic : ContinuousAt (fun z => l.cubic m (v z) (x z)) y :=
  (((l.ck3 m hv hx).div (l.ck0 m hv hx) (l.k0_pos _ _ _).ne').sub
    ((continuousAt_const.mul (l.c_ratio m hv hx)).mul (l.c_gain m hv hx))).sub
      ((continuousAt_const.mul (l.c_gain m hv hx)).mul (l.c_susc m hv hx))

end

variable (m : Coeff)

def step (t : ℝ) : Leaf where
  F := l.value m t
  u := l.gain m t
  v := l.susc m t
  w := l.cubic m t
  dF := l.dx_value m t
  du := l.dx_gain m t
  dv := l.dx_susc m t
  cw := continuous_iff_continuousAt.mpr fun _ => l.c_cubic _ continuousAt_const continuousAt_id
  bp x := l.susc_lo t x m.property.1
  bv x := l.susc_hi t x m.property.2
  bw := by
    obtain ⟨C,hC⟩ := l.bw
    exact ⟨C+7,fun x => l.cubic_bound t x m.property hC⟩

lemma wt_step (t : ℝ) : (l.step m t).wt m = H t (l.wt m) :=
  funext (l.ex_value m t)

@[simp] lemma step_zero : l.step m 0 = l := by
  apply Leaf.ext
  intro z
  by_cases h : (m:ℝ) = 0
  · simp [step,value,h]
  simp [step,value,h,k0,wt,mul_div_cancel_left₀ _ h]

lemma log_step {t : ℝ} (hm : (m:ℝ) ≠ 0) (z : ℝ) :
    (l.step m t).F z = log (H t (l.wt m) z)/(m:ℝ) := ite_eq_right hm

lemma add_step {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (l.step m t).step m s = l.step m (s+t) := by
  apply Leaf.ext
  intro z
  by_cases h : (m:ℝ) = 0
  · simp only [step,value,h,ite_true]
    unfold value; simp only [ite_true]
    exact H_add_time hs ht l.egF z
  rw [log_step _ _ h,log_step _ _ h,wt_step,H_add_time hs ht (l.egwt m)]

variable (b : ℝ) {t : ℝ}

def path (t : ℝ) := l.step m (b-t)

@[simp] lemma path_end : l.path m b b = l := by simp [path]

lemma path_F (ht : t < b) (x : ℝ) :
    HasDerivAt (fun r => (l.path m b r).F x)
      (-((l.path m b t).v x + m.val*((l.path m b t).u x)^2)/2) t := by
  have h := (l.dt_value m x (sub_pos.mpr ht)).comp t ((hasDerivAt_id' t).const_sub b)
  simpa only [Function.comp_def,mul_neg,mul_one,neg_div] using! h

lemma path_u (ht : t < b) (x : ℝ) :
    HasDerivAt (fun r => (l.path m b r).u x)
      (-((l.path m b t).w x + 2*m.val*(l.path m b t).u x*(l.path m b t).v x)/2) t := by
  have h := (l.dt_gain m x (sub_pos.mpr ht)).comp t ((hasDerivAt_id' t).const_sub b)
  simpa only [Function.comp_def,mul_neg,mul_one,neg_div] using! h

variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]

lemma cont_path {v x : Y → ℝ} (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun z => (l.path m b (v z)).F (x z)) :=
  continuous_iff_continuousAt.mpr fun _ => l.c_value _
    (continuousAt_const.sub hv.continuousAt) hx.continuousAt

lemma cont_control {v x : Y → ℝ} (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun z => (l.path m b (v z)).u (x z)) :=
  continuous_iff_continuousAt.mpr fun _ => l.c_gain _
    (continuousAt_const.sub hv.continuousAt) hx.continuousAt

lemma cont_curv {v x : Y → ℝ} (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun z => (l.path m b (v z)).v (x z)) :=
  continuous_iff_continuousAt.mpr fun _ => l.c_susc _
    (continuousAt_const.sub hv.continuousAt) hx.continuousAt

end Leaf
end
end OddSpin.Heat
