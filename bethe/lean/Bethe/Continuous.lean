module
public import Bethe.Calibration

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Channel Filter Topology
open scoped Classical

variable {I : Type*} {l : Filter I} {X Y W' : I → ℝ}
variable {c w x y u v x' y' u' v' : ℝ}


theorem tendsto_forward (hc : 0 < c) (hw : 0 ≤ w) (hu : UnitProb u)
    (tw : Tendsto W' l (𝓝 w)) (ty : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => Fit.forward c (W' i) (Y i) u) l (𝓝 (Fit.forward c w y u)) := by
  have tp : Tendsto (fun i => plus (W' i) u) l (𝓝 (plus w u)) :=
    (tw.mul_const u).const_add 1
  have tn : Tendsto (fun i => minus c (W' i) u) l (𝓝 (minus c w u)) :=
    ((tw.mul_const (1-u)).div_const c).const_add 1
  exact (ty.mul (((tw.const_add 1).const_mul u).div tp (plus_pos hw hu).ne')).add
    ((ty.const_sub 1).mul (tendsto_const_nhds.div tn (minus_pos hc hw hu).ne'))

theorem tendsto_send (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y)
    (tw : Tendsto W' l (𝓝 w)) (tx : Tendsto X l (𝓝 x)) (ty : Tendsto Y l (𝓝 y))
    (h : ∀ᶠ i in l, 0 ≤ W' i ∧ UnitProb (X i) ∧ UnitProb (Y i)) :
    Tendsto (fun i => send c (W' i) (X i) (Y i)) l (𝓝 (send c w x y)) := by
  have ha := send_fit hc hw hx hy
  apply tendsto_order.mpr
  constructor
  · intro u hu
    rcases lt_or_ge u 0 with hp|hp
    · filter_upwards [h] with i hi
      exact hp.trans_le (send_fit hc hi.1 hi.2.1 hi.2.2).hu.1
    have hu' : UnitProb u := ⟨hp,hu.le.trans ha.hu.2⟩
    have hl := Fit.forward_strict hc hw hy hu' ha.hu hu
    rw [Fit.forward_eq hc hw ha] at hl
    filter_upwards [h,(tendsto_forward hc hw hu' tw ty).eventually_lt tx hl] with i hi hh
    have hb := send_fit hc hi.1 hi.2.1 hi.2.2
    by_contra! hn
    rcases hn.eq_or_lt with hn|hn
    · exact hh.ne (hn ▸ Fit.forward_eq hc hi.1 hb)
    have hs := Fit.forward_strict hc hi.1 hi.2.2 hb.hu hu' hn
    rw [Fit.forward_eq hc hi.1 hb] at hs
    exact hh.not_ge hs.le
  intro u hu
  rcases lt_or_ge 1 u with hp|hp
  · filter_upwards [h] with i hi
    exact (send_fit hc hi.1 hi.2.1 hi.2.2).hu.2.trans_lt hp
  have hu' : UnitProb u := ⟨ha.hu.1.trans hu.le,hp⟩
  have hl := Fit.forward_strict hc hw hy ha.hu hu' hu
  rw [Fit.forward_eq hc hw ha] at hl
  filter_upwards [h,tx.eventually_lt (tendsto_forward hc hw hu' tw ty) hl] with i hi hh
  have hb := send_fit hc hi.1 hi.2.1 hi.2.2
  by_contra! hn
  rcases hn.eq_or_lt with hn|hn
  · rw [hn,Fit.forward_eq hc hi.1 hb] at hh;exact hh.false
  have hs := Fit.forward_strict hc hi.1 hi.2.2 hu' hb.hu hn
  rw [Fit.forward_eq hc hi.1 hb] at hs
  exact hh.not_ge hs.le

theorem tendsto_minus (_hc : 0 < c) (tw : Tendsto W' l (𝓝 w)) (tx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => minus c (W' i) (X i)) l (𝓝 (minus c w x)) :=
  ((tw.mul (tx.const_sub 1)).div_const c).const_add 1

theorem tendsto_shift (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x)
    (tw : Tendsto W' l (𝓝 w)) (tx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => shift c (W' i) (X i)) l (𝓝 (shift c w x)) := by
  have ht : Tendsto (fun i => plus (W' i) (X i)) l (𝓝 (plus w x)) := (tw.mul tx).const_add 1
  exact (ht.div (tendsto_minus hc tw tx) (minus_pos hc hw hx).ne').log
    (div_pos (plus_pos hw hx) (minus_pos hc hw hx)).ne'

theorem tendsto_incoming (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y)
    (tw : Tendsto W' l (𝓝 w)) (tx : Tendsto X l (𝓝 x)) (ty : Tendsto Y l (𝓝 y))
    (h : ∀ᶠ i in l, 0 ≤ W' i ∧ UnitProb (X i) ∧ UnitProb (Y i)) :
    Tendsto (fun i => incoming c (W' i) (X i) (Y i)) l (𝓝 (incoming c w x y)) :=
  tendsto_shift hc hw (send_fit hc hw hx hy).hv tw (tendsto_send hc hw hy hx tw ty tx
    (h.mono fun _ hi => ⟨hi.1,hi.2.2,hi.2.1⟩))

theorem tendsto_K (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y)
    (tw : Tendsto W' l (𝓝 w)) (tx : Tendsto X l (𝓝 x)) (ty : Tendsto Y l (𝓝 y))
    (h : ∀ᶠ i in l, 0 ≤ W' i ∧ UnitProb (X i) ∧ UnitProb (Y i)) :
    Tendsto (fun i => K c (W' i) (X i) (Y i)) l (𝓝 (K c w x y)) := by
  have t1 := tendsto_send hc hw hx hy tw tx ty h
  have t2 := tendsto_send hc hw hy hx tw ty tx (h.mono fun _ hi => ⟨hi.1,hi.2.2,hi.2.1⟩)
  have hu := (send_fit hc hw hx hy).hu
  have hv := (send_fit hc hw hx hy).hv
  have tm := (tw.mul ((t1.mul t2).add (((t1.const_sub 1).mul (t2.const_sub 1)).div_const c))).const_add 1
  have t := (((((tendsto_minus hc tw t2).log (minus_pos hc hw hv).ne').add
    (tx.mul (tendsto_shift hc hw hv tw t2))).add
      (((tendsto_minus hc tw t1).log (minus_pos hc hw hu).ne').add
        (ty.mul (tendsto_shift hc hw hu tw t1)))).sub
        (tm.log (Channel.pos hc hw hu hv).ne')).sub ((tw.const_add 1).log (by positivity))
  rw [K,Fit.exact_L hc hw (send_fit hc hw hx hy)]
  apply t.congr'
  filter_upwards [h] with i hi
  exact congrArg (· - log (1+W' i)) (Fit.exact_L hc hi.1 (send_fit hc hi.1 hi.2.1 hi.2.2)).symm

end
end Bethe
