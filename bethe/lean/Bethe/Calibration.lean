module
public import Bethe.Monge

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Channel Filter Topology
open scoped Classical

variable {c w x y u v x' y' u' v' : ℝ}

namespace Fit

def forward (c w y u : ℝ) := y*(u*(1+w)/plus w u) + (1-y)*(u/minus c w u)

theorem forward_eq (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) :
    forward c w y u = x := by
  have hm := Channel.pos hc hw h.hu h.hv
  have hp := plus_pos hw h.hu
  have hn := minus_pos hc hw h.hu
  have hy : (1-y)*M c w u v = (1-v)*minus c w u := by
    have ha := posterior h.flip.left false
    rw [Channel.symm] at ha
    exact ha
  apply mul_right_cancel₀ hm.ne'
  rw [forward,add_mul,mul_right_comm y,mul_right_comm (1-y),h.right,hy,h.left,show plus w v = 1+w*v from rfl]
  field_simp
  ring

theorem forward_strict (hc : 0 < c) (hw : 0 ≤ w) (hy : UnitProb y)
    (hu : UnitProb u) (hv : UnitProb v) (h : u < v) :
    forward c w y u < forward c w y v := by
  have ha : u*(1+w)/plus w u < v*(1+w)/plus w v := by
    rw [div_lt_div_iff₀ (plus_pos hw hu) (plus_pos hw hv)]
    unfold plus
    linarith only [mul_lt_mul_of_pos_right h (show 0 < 1+w by positivity)]
  have hb : u/minus c w u < v/minus c w v :=
    (div_lt_div_of_pos_right h (minus_pos hc hw hu)).trans_le
      (div_le_div_of_nonneg_left hv.1 (minus_pos hc hw hv) (minus_anti hc hw h.le))
  rcases hy.1.eq_or_lt with h0|h0
  · rw [← h0,forward,forward,zero_mul,zero_mul,zero_add,zero_add,sub_zero,one_mul,one_mul]
    exact hb
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha h0)
    (mul_le_mul_of_nonneg_left hb.le (sub_nonneg.mpr hy.2))

theorem send_le (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) (h' : Fit c w x' y u' v')
    (he : x ≤ x') : u ≤ u' := by
  by_contra! hh
  have ht := forward_strict hc hw (marginal hc hw h.flip) h'.hu h.hu hh
  rw [forward_eq hc hw h,forward_eq hc hw h'] at ht
  exact he.not_gt ht

theorem unique (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) (h' : Fit c w x y u' v') :
    u = u' := le_antisymm (send_le hc hw h h' le_rfl) (send_le hc hw h' h le_rfl)

end Fit

/-- The cavity probability at the first end of the optimum edge. -/
def send (c w x y : ℝ) :=
  if h : ∃ u v, Fit c w x y u v then h.choose else 0

theorem send_eq (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) :
    send c w x y = u := by
  have he : ∃ u v, Fit c w x y u v := ⟨_,_,h⟩
  rw [send,dite_eq_left he]
  exact Fit.unique hc hw he.choose_spec.choose_spec h

theorem send_fit (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y) :
    Fit c w x y (send c w x y) (send c w y x) := by
  obtain ⟨u,v,h⟩ := Fit.exists_fit hc hw hx hy
  rw [send_eq hc hw h,send_eq hc hw h.flip];exact h

def incoming (c w x y : ℝ) := shift c w (send c w y x)

theorem edge_support (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y)
    (hx' : UnitProb x') :
    K c w x' y ≤ K c w x y + (x'-x)*incoming c w x y :=
  Fit.K_upper' hc hw (send_fit hc hw hx hy) hx'

theorem edge_support₂ (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y)
    (hy' : UnitProb y') :
    K c w x y' ≤ K c w x y + (y'-y)*incoming c w y x :=
  Fit.K_upper hc hw (send_fit hc hw hx hy) hy'

theorem incoming_bound (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y) :
    |incoming c w x y| ≤ log (1+w) + log (1+w/c) :=
  shift_bound hc hw (send_fit hc hw hx hy).hv

end
end Bethe
