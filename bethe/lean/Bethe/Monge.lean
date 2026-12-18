module
public import Bethe.Fit

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Channel
open scoped Classical

variable {c w x y u v x' y' u' v' : ℝ}

namespace Channel

theorem plus_mono (hw : 0 ≤ w) (h : u ≤ v) : plus w u ≤ plus w v :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left h hw)
theorem minus_anti (hc : 0 < c) (hw : 0 ≤ w) (h : u ≤ v) : minus c w v ≤ minus c w u :=
  add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left h _) hw) hc.le)
theorem shift_mono (hc : 0 < c) (hw : 0 ≤ w) (hu : UnitProb u) (hv : UnitProb v) (h : u ≤ v) :
    shift c w u ≤ shift c w v := by
  rw [shift_eq hc hw hu,shift_eq hc hw hv]
  exact sub_le_sub (log_le_log (plus_pos hw hu) (plus_mono hw h))
    (log_le_log (minus_pos hc hw hv) (minus_anti hc hw h))

theorem shift_bound (hc : 0 < c) (hw : 0 ≤ w) (hu : UnitProb u) :
    |shift c w u| ≤ log (1+w) + log (1+w/c) := by
  have ha := shift_mono hc hw (show UnitProb 0 from ⟨le_rfl,zero_le_one⟩) hu hu.1
  have hb := shift_mono hc hw hu (show UnitProb 1 from ⟨zero_le_one,le_rfl⟩) hu.2
  have hp : 0 ≤ log (1+w) := log_nonneg (le_add_of_nonneg_right hw)
  have hn : 0 ≤ log (1+w/c) := log_nonneg (le_add_of_nonneg_right (div_nonneg hw hc.le))
  simp [shift,plus,minus] at ha hb
  rw [abs_le]; unfold shift plus minus
  exact ⟨by linarith only [ha,hp],by linarith only [hb,hn]⟩

end Channel
namespace Fit

theorem exact_joint (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) :
    edgeTerm c w x y (joint hc hw h) = log (minus c w v) + x*shift c w v +
      (log (minus c w u) + y*shift c w u) - log (M c w u v) := by
  have he := Dual.exact_value hc hw (Channel.pos hc hw h.hu h.hv) (resp_pos hc hw h.hv)
    (resp_pos hc hw h.hu) (coupled hc hw h) (ref_eq hc hw h)
  rwa [Dual.objective,resp_mean hc hw h.hv,resp_mean hc hw h.hu] at he

theorem exact_L (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) :
    L c w x y = log (minus c w v) + x*shift c w v +
      (log (minus c w u) + y*shift c w u) - log (M c w u v) :=
  le_antisymm (Channel.support hc hw h.hu h.hv (marginal hc hw h) (marginal hc hw h.flip) h.left)
    ((exact_joint hc hw h).symm.trans_le
      (edge_le hc hw (marginal hc hw h) (marginal hc hw h.flip) (coupled hc hw h)))

theorem maximum (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) :
    edgeTerm c w x y (joint hc hw h) = L c w x y :=
  (exact_joint hc hw h).trans (exact_L hc hw h).symm

theorem mono (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) (h' : Fit c w x' y' u' v')
    (hu : u ≤ u') (hv : v ≤ v') : x ≤ x' := by
  apply le_of_mul_le_mul_right _ (mul_pos (Channel.pos hc hw h.hu h.hv) (Channel.pos hc hw h'.hu h'.hv))
  rw [← mul_assoc,← mul_assoc,h.left,mul_right_comm x',h'.left,Channel.split,Channel.split]
  have ha : u*(1-u') ≤ u'*(1-u) := by linarith
  have hb := mul_le_mul (plus_mono hw hv) (minus_anti hc hw hv)
    (minus_pos hc hw h'.hv).le (plus_pos hw h'.hv).le
  have ht := mul_le_mul ha hb (mul_pos (plus_pos hw h.hv) (minus_pos hc hw h'.hv)).le
    (mul_nonneg h'.hu.1 (sub_nonneg.mpr h.hu.2))
  linarith only [ht]

theorem K_upper (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) (hy : UnitProb y') :
    K c w x y' ≤ K c w x y + (y'-y)*shift c w u := by
  have hs := support hc hw h.hu h.hv (marginal hc hw h) hy h.left
  rw [K,K,exact_L hc hw h]
  linarith only [hs]

end Fit

theorem K_symm (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y) :
    K c w x y = K c w y x := by
  obtain ⟨u,v,h⟩ := Fit.exists_fit hc hw hx hy
  rw [K,K,Fit.exact_L hc hw h,Fit.exact_L hc hw h.flip,Channel.symm];ring

theorem Fit.K_upper' (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) (hx : UnitProb x') :
    K c w x' y ≤ K c w x y + (x'-x)*shift c w v := by
  have hy := Fit.marginal hc hw h.flip
  rw [K_symm hc hw hx hy,K_symm hc hw (Fit.marginal hc hw h) hy]
  exact Fit.K_upper hc hw h.flip hx

/-- Increasing differences on the *closed* square, obtained by comparing
two exact one-coordinate supports. No boundary differentiation is needed. -/
theorem K_monge (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y)
    (hx' : UnitProb x') (hy' : UnitProb y') (hxx : x ≤ x') (hyy : y ≤ y') :
    K c w x y' + K c w x' y ≤ K c w x y + K c w x' y' := by
  obtain ⟨u,v,h⟩ := Fit.exists_fit hc hw hx hy
  obtain ⟨u',v',h'⟩ := Fit.exists_fit hc hw hx' hy'
  rcases le_total u u' with hu|hu
  · have hh := mul_le_mul_of_nonneg_left (shift_mono hc hw h.hu h'.hu hu) (sub_nonneg.mpr hyy)
    linarith only [Fit.K_upper hc hw h hy',Fit.K_upper hc hw h' hy,hh]
  rcases le_total v v' with hv|hv
  · have hh := mul_le_mul_of_nonneg_left (shift_mono hc hw h.hv h'.hv hv) (sub_nonneg.mpr hxx)
    linarith only [Fit.K_upper' hc hw h hx',Fit.K_upper' hc hw h' hx,hh]
  rw [le_antisymm hxx (Fit.mono hc hw h' h hu hv),add_comm]

end
end Bethe
