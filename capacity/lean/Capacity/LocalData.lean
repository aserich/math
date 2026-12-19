module

public import Capacity.Costs
public import Capacity.Saturation

/-! Local energy inequality at a finite iterate, before reaching a fixed pair. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace Ch

theorem pair_drop {x x' y y' : BC} (hx : x ≤ x') (hy : y ≤ y') :
    (x.pair y).residual fair ≤ (x'.pair y').residual fair +
      (x.residual fair - x'.residual fair + (y.residual fair - y'.residual fair)) := by
  have ha := gain_anti fair hx y
  have hb := gain_anti fair hy x'
  unfold residual gain at *
  linarith only [ha,hb,info_swap fair y x',info_swap fair y' x']

end Ch

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible)

def shortfall (μ x y : Messages ι) (i : ι) (b : Bool) :=
  ((μ i b).residual fair - (x i b).residual fair) +
    ((y i b).residual fair - (receive x i b).residual fair)

variable {μ x y : Messages ι}
omit [Fintype ι] [DecidableEq ι] in
theorem shortfall_nn (hx : μ ≤ x) (hy : y ≤ receive x) (i : ι) (b : Bool) :
    0 ≤ shortfall μ x y i b :=
  add_nonneg (sub_nonneg.mpr (Ch.residual_anti _ (hx i b)))
    (sub_nonneg.mpr (Ch.residual_anti _ (hy i b)))

theorem discrepancy (hx : μ ≤ x) (hy : y ≤ receive x)
    (hu : μ ≤ P.send Q y) (i : ι) (b : Bool) :
    ((P.send Q y i b).pair (y i b)).residual fair ≤
      ((x i b).pair (receive x i b)).residual fair + shortfall μ x y i b :=
  (Ch.residual_anti _ (Ch.pair_mono (hu i b) (le_refl _))).trans
    (Ch.pair_drop (hx i b) (hy i b))

omit [DecidableEq ι] in
theorem shortfall_sum (μ x y : Messages ι) :
    (∑ i,16*(P.n i:ℝ)*(shortfall μ x y i false + shortfall μ x y i true)) =
      (P.E μ - P.E x) + (P.E y - P.E (receive x)) := by
  simp only [E,weigh,Fintype.sum_bool,shortfall,← sum_sub_distrib,← sum_add_distrib]
  exact Fintype.sum_congr _ _ fun i ↦ by ring

/-- Cost with the incidence term evaluated at the current site message. -/
def energy (μ x y : Messages ι) := P.R Q y + P.V x - P.U y μ

theorem potential (hx : μ ≤ x) (hy : y ≤ receive x) :
    (∑ i, ((P.n i:ℝ)*totalCorrelation (x i false).spectrum (x i true).spectrum -
      (P.k i:ℝ)*P.h y i)) - P.G Q y - (P.E μ - P.E x) ≤ P.energy Q μ x y - P.H₀ := by
  rw [energy,site_identity,sum_sub_distrib,← P.check_identity]
  have hu : P.U y μ - P.U y x ≤ P.E μ - P.E x := (P.system Q).prior_hi _ _ _ hx
  have hv : P.U y x ≤ P.U (receive x) x :=
    P.weigh_le fun i b ↦ Ch.gain_mono fair (hy i b) _
  linarith only [hu,hv]

def data {δ : ℝ} (hm : P.Meets Q δ)
    (hx : μ ≤ x) (hy : y ≤ receive x) (hu : μ ≤ P.send Q y) :
    SiteData (ι:=ι) univ δ (P.E μ-P.E x) (P.E y-P.E (receive x)) (P.energy Q μ x y - P.H₀)
    where
  μ i := (x i false).spectrum
  ν i := (x i true).spectrum
  n i := P.n i
  k i := P.k i
  h := P.h y
  u := P.h y
  v := P.v Q y
  d i := shortfall μ x y i false
  e i := shortfall μ x y i true
  G := P.G Q y
  hn i := Nat.cast_nonneg _
  hh := P.h_range y
  hu i := by linarith only [(P.h_range y i).1]
  hc i := by linarith only [(P.h_range y i).2]
  hv i := (P.v_range Q y i).1
  hd i := shortfall_nn hx hy _ _
  he i := shortfall_nn hx hy _ _
  hdu i := by
    have hh := P.discrepancy Q hx hy hu i false
    rw [P.send_full] at hh
    exact hh.trans_eq (congrArg (· + shortfall μ x y i false) (Row.post_p (x i)))
  hev i := by
    have hh := P.discrepancy Q hx hy hu i true
    rw [P.send_full] at hh
    exact hh.trans_eq (congrArg (· + shortfall μ x y i true) (Row.post_v (x i)))
  constraints S _ := P.margin_subset Q y hm S
  discrepancy := P.shortfall_sum μ x y
  hA := sub_nonneg.mpr (P.E_anti hx)
  hB := sub_nonneg.mpr (P.E_anti hy)
  potential := P.potential Q hx hy

end Layout
end
end Capacity

