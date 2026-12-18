module
public import Bethe.DecoratedLimit

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {x : T.V → ℝ} {y : S.V → ℝ} {P Q Q' : Paint}
  {a : T.V} {b : S.V} {r : ℕ} {c W t L : ℝ} {f : ℕ → ℝ}

theorem Same.greatest_law (h : T.Same S) (hc : 0 < c) (hT : T.Bounded W) (hS : S.Bounded L)
    (hx : T.Greatest c x) (hy : S.Greatest c y) : T.JointLaw S x y := by
  obtain ⟨F,hF⟩ := deterministic hc hT
  obtain ⟨gx,h₁⟩ := hF T (.refl T) hT
  obtain ⟨gy,h₂⟩ := hF S h hS
  refine JointLaw.limit (fun n => ((F n).trial T).meas) (fun n => ((F n).trial S).meas)
    (fun n => h.rule_law (F n)) hx.1.1.meas hy.1.1.meas ?_ ?_
  · filter_upwards [h₁,hx.unique gx] with v hv he
    rwa [he]
  filter_upwards [h₂,hy.unique gy] with v hv he
  rwa [he]

/-- At a positive differentiability point, two maximizing decorations
on different probability spaces agree in law jointly with *all* original
marks. The equality is tested on arbitrary radii and Borel palettes. -/
theorem unique_decoration (h : T.Same S) (hc : 0 < c) (hT : T.Bounded W) (hS : S.Bounded L)
    (ht : 0 < t) {d : ℝ} (hd : HasDerivAt (T.curve c) d t) (hx : T.On c t x) (hy : S.On c t y) :
    T.JointLaw S x y := by
  obtain ⟨F,hF⟩ := deterministic hc (T.field_bounded hT ht.le)
  obtain ⟨gx,h₁⟩ := hF _ (.refl _) (T.field_bounded hT ht.le)
  obtain ⟨gy,h₂⟩ := hF _ (h.field ht.le) (S.field_bounded hS ht.le)
  let A (n : ℕ) := (F n).shift ht.le
  refine JointLaw.limit (fun n => ((A n).trial T).meas) (fun n => ((A n).trial S).meas)
    (fun n => h.rule_law (A n)) hx.trial.meas hy.trial.meas ?_ ?_
  · filter_upwards [h₁,(greatest_at hc hT ht hd hx).unique gx] with v hv he
    rwa [he]
  rw [h.curve] at hd
  filter_upwards [h₂,(greatest_at hc hS ht hd hy).unique gy] with v hv he
  rwa [he]

theorem unique_integral_max (h : T.Same S) (hc : 0 < c) (hT : T.Bounded W) (hS : S.Bounded L)
    (ht : 0 < t) {d : ℝ} (hd : HasDerivAt (T.curve c) d t) (hx : T.Trial c x) (hy : S.Trial c y)
    (ex : (T.field t ht.le).extended c x = (T.curve c t : EReal))
    (ey : (S.field t ht.le).extended c y = (T.curve c t : EReal)) :
    T.JointLaw S x y := by
  rw [T.curve_field c ht.le] at ex
  rw [h.curve,S.curve_field c ht.le] at ey
  exact unique_decoration h hc hT hS ht hd
    ((on_iff ht.le).mpr (((hx.field ht.le).extended_max hc (T.field_bounded hT ht.le)).mp ex))
    ((on_iff ht.le).mpr (((hy.field ht.le).extended_max hc (S.field_bounded hS ht.le)).mp ey))

end
end Bethe.Tree
