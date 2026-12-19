module

public import OddSpin.HeatLeaf

@[expose] public section
open Real Filter Topology Set
namespace OddSpin.Heat.Leaf
noncomputable section

/-! # The log-power mean and its three spatial derivatives -/

variable (l : Leaf) (m t x : ℝ)

def k0 := H t (l.wt m) x
def k1 := H t (l.first m) x
def k2 := H t (l.second m) x
def k3 := H t (l.third m) x

def value := if m = 0 then H t l.F x else log (l.k0 m t x)/m
def gain := l.k1 m t x/l.k0 m t x
def ratio := l.k2 m t x/l.k0 m t x
def susc := l.ratio m t x - m*l.gain m t x^2
def cubic := l.k3 m t x/l.k0 m t x - m*l.ratio m t x*l.gain m t x -
  2*m*l.gain m t x*l.susc m t x

lemma k0_pos : 0 < l.k0 m t x := H_pos t x (l.egwt _) (l.wt_pos _)

lemma dx0 : HasDerivAt (l.k0 m t) (m*l.k1 m t x) x := by
  have h := space (l.egwt m) ((eg_const m).mul (l.eg1 m)) (l.dw m) t x
  rw [H_mul] at h
  exact h

lemma dx1 : HasDerivAt (l.k1 m t) (l.k2 m t x) x :=
  space (l.eg1 _) (l.eg2 _) (l.d1 _) t x

lemma dx2 : HasDerivAt (l.k2 m t) (l.k3 m t x) x :=
  space (l.eg2 _) (l.eg3 _) (l.d2 _) t x

@[simp] lemma k0_zero : l.k0 0 t x = 1 := by unfold k0 wt; simp
@[simp] lemma k1_zero : l.k1 0 t x = H t l.u x := by unfold k1 first wt; simp
@[simp] lemma k2_zero : l.k2 0 t x = H t l.v x := by unfold k2 second wt; simp

lemma ex_value : exp (m*l.value m t x) = l.k0 m t x := by
  by_cases hm : m = 0
  · simp [hm]
  rw [value,ite_eq_right hm,mul_div_cancel₀ _ hm,exp_log (l.k0_pos _ _ _)]

lemma dx_value : HasDerivAt (l.value m t) (l.gain m t x) x := by
  by_cases hm : m = 0
  · subst m
    unfold value
    simpa only [ite_true,gain,k0_zero,k1_zero,div_one] using
      space l.egF l.egu l.dF t x
  unfold value
  simp only [ite_eq_right hm]
  convert ((l.dx0 m t x).log (l.k0_pos _ _ _).ne').div_const m using 1
  rw [gain]
  field_simp

lemma dx_gain : HasDerivAt (l.gain m t) (l.susc m t x) x := by
  convert (l.dx1 m t x).div (l.dx0 m t x) (l.k0_pos m t x).ne' using 1
  · rfl
  have := l.k0_pos m t x
  unfold susc ratio gain
  field_simp

lemma dx_ratio : HasDerivAt (l.ratio m t)
    (l.k3 m t x/l.k0 m t x - m*l.ratio m t x*l.gain m t x) x := by
  convert (l.dx2 m t x).div (l.dx0 m t x) (l.k0_pos m t x).ne' using 1
  · rfl
  have := l.k0_pos m t x
  unfold ratio gain
  field_simp

lemma dx_susc : HasDerivAt (l.susc m t) (l.cubic m t x) x := by
  convert (l.dx_ratio m t x).sub (((l.dx_gain m t x).pow 2).const_mul m) using 1
  · rfl
  unfold cubic
  ring

variable {t}

lemma dt0 (ht : 0 < t) :
    HasDerivAt (fun s => l.k0 m s x) (m*l.k2 m t x/2) t := by
  have hd (z : ℝ) : HasDerivAt (fun y => m*l.first m y) (m*l.second m z) z :=
    (l.d1 m z).const_mul m
  have h := variance (l.egwt m) ((eg_const m).mul (l.eg1 m)) ((eg_const m).mul (l.eg2 m))
    (l.dw m) hd ht x
  rw [H_mul] at h
  exact h

lemma dt1 (ht : 0 < t) :
    HasDerivAt (fun s => l.k1 m s x) (l.k3 m t x/2) t :=
  variance (l.eg1 _) (l.eg2 _) (l.eg3 _) (l.d1 _) (l.d2 _) ht x

/-- The heat equation for an interval of constant coefficient m. -/
theorem dt_value (ht : 0 < t) :
    HasDerivAt (fun s => l.value m s x)
      ((l.susc m t x + m*l.gain m t x^2)/2) t := by
  by_cases hm : m = 0
  · subst m
    simpa [value,susc,ratio] using variance l.egF l.egu l.egv l.dF l.du ht x
  simp only [value,ite_eq_right hm,susc,sub_add_cancel,ratio]
  convert ((l.dt0 m x ht).log (l.k0_pos _ _ _).ne').div_const m using 1
  have := l.k0_pos m t x
  field_simp

theorem dt_gain (ht : 0 < t) :
    HasDerivAt (fun s => l.gain m s x)
      ((l.cubic m t x + 2*m*l.gain m t x*l.susc m t x)/2) t := by
  convert (l.dt1 m x ht).div (l.dt0 m x ht) (l.k0_pos _ _ _).ne' using 1
  · rfl
  rw [cubic,sub_add_cancel]
  have := l.k0_pos m t x
  unfold ratio gain
  field_simp

end
end OddSpin.Heat.Leaf
