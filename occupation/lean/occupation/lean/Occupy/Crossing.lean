module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

/-- The derivative is nonnegative at the last zero before reaching
a strictly positive value. Constant zero intervals cause no difficulty. -/
theorem up_zero {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (cont : ContinuousOn g (Icc a b)) (left : g a < 0) (right : 0 < g b) :
    ∃ u ∈ Ioo a b, g u = 0 ∧ 0 ≤ deriv g u := by
  let A := Icc a b ∩ g ⁻¹' ({0} : Set ℝ)
  have cp : IsCompact A := isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have ne : A.Nonempty := by
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc hab.le cont
      (show (0:ℝ) ∈ Icc (g a) (g b) from ⟨left.le,right.le⟩)
    exact ⟨x,hx,eq⟩
  obtain ⟨u,⟨hu,root⟩,last⟩ := cp.exists_isGreatest ne
  change g u = 0 at root
  have lt : u < b := hu.2.lt_of_ne (by rintro rfl; linarith)
  refine ⟨u,⟨hu.1.lt_of_ne (by rintro rfl; linarith),lt⟩,root,?_⟩
  by_contra! neg
  have dt := hasDerivAt_iff_tendsto_slope.mp
    (differentiableAt_of_deriv_ne_zero neg.ne).hasDerivAt
  have low : ∀ᶠ x in 𝓝[>] u, slope g u x < 0 :=
    nhdsGT_le_nhdsNE u (dt.eventually (gt_mem_nhds neg))
  have x1 : ∀ᶠ x in 𝓝[>] u, u < x := self_mem_nhdsWithin
  have x2 : ∀ᶠ x in 𝓝[>] u, x < b := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds lt)
  obtain ⟨x,hx,ux,xb⟩ := (low.and (x1.and x2)).exists
  change x < b at xb
  rw [slope_def_field,root,sub_zero] at hx
  have gx : g x < 0 := by
    have h := (div_lt_iff₀ (sub_pos.mpr ux)).mp hx
    simpa using h
  have sub : Icc x b ⊆ Icc a b := Icc_subset_Icc (hu.1.trans ux.le) le_rfl
  obtain ⟨y,hy,eq⟩ := intermediate_value_Icc xb.le (cont.mono sub)
    (show (0:ℝ) ∈ Icc (g x) (g b) from ⟨gx.le,right.le⟩)
  exact (ux.trans_le hy.1).not_ge (last (show y ∈ A from ⟨sub hy,eq⟩))

/-- Three slope tests reduce nonnegativity to an impossibility
for the curvatures at two stationary points. -/
theorem no_dip {L G : ℝ → ℝ}
    (diff : ∀ u, 0 ≤ u → HasDerivAt L (G u) u)
    (smooth : ∀ u, 0 < u → DifferentiableAt ℝ G u)
    (start : 0 ≤ L 0) (finish : Tendsto L atTop (𝓝 0))
    (tail : ∀ᶠ u in atTop, 0 < L u)
    (order : ∀ u v, 0 < u → u < v → G u = 0 → G v = 0 →
         0 ≤ deriv G u → deriv G v ≤ 0 → False) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ L t := by
  by_contra! low
  have tp : 0 < t := ht.lt_of_ne (by rintro rfl; linarith)
  obtain ⟨b,bt,bp⟩ := ((eventually_gt_atTop t).and tail).exists
  obtain ⟨c,cb,cl⟩ := ((eventually_gt_atTop b).and
    (finish.eventually (gt_mem_nhds bp))).exists
  have mvt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
      ∃ u ∈ Ioo x y, G u = (L y - L x) / (y - x) :=
    exists_hasDerivAt_eq_slope L G h
      (fun v hv => (diff v (hx.trans hv.1)).continuousAt.continuousWithinAt)
      (fun v hv => diff v (hx.trans hv.1.le))
  obtain ⟨x,hx,gx⟩ := mvt le_rfl tp
  obtain ⟨y,hy,gy⟩ := mvt ht bt
  obtain ⟨z,hz,gz⟩ := mvt (ht.trans bt.le) cb
  have xneg : G x < 0 := gx ▸ div_neg_of_neg_of_pos
    (sub_neg.mpr (low.trans_le start)) (sub_pos.mpr tp)
  have ypos : 0 < G y := gy ▸ div_pos (sub_pos.mpr (low.trans bp)) (sub_pos.mpr bt)
  have zneg : G z < 0 := gz ▸ div_neg_of_neg_of_pos
    (sub_neg.mpr cl) (sub_pos.mpr cb)
  obtain ⟨u,hu,h0,h1⟩ := up_zero (hx.2.trans hy.1)
    (fun w hw => (smooth w (hx.1.trans_le hw.1)).continuousAt.continuousWithinAt)
    xneg ypos
  have y0 := tp.trans hy.1
  obtain ⟨v,hv,h2,h3⟩ := up_zero (g:=fun x => -G x) (hy.2.trans hz.1)
    (fun w hw => (smooth w (y0.trans_le hw.1)).continuousAt.neg.continuousWithinAt)
    (neg_neg_of_pos ypos) (neg_pos.mpr zneg)
  have dv : deriv (fun x => -G x) v = -deriv G v :=
    (smooth v (y0.trans hv.1)).hasDerivAt.neg.deriv
  exact order u v (hx.1.trans hu.1) (hu.2.trans hv.1) h0
    (neg_eq_zero.mp h2) h1 (by rw [dv] at h3; linarith)

end
end Occupy

