module

public import Capacity.Bethe
public import Capacity.Endpoints
public import Capacity.SiteZ

/-! The Bethe problem over base density-evolution fixed points.
Output renamings and extraneous independent data are immaterial. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

def similar {A : Type*} [Preorder A] (x y : A) := x ≤ y ∧ y ≤ x

namespace Ch

theorem blind (x : BC) (h : 1 ≤ x.Z) : x ≤ null B₂ :=
  null_of_m x (le_antisymm (by nlinarith only [h,x.m_Z_bounds.2]) (moment_range _ _).1)

theorem agree_info {A : Type} [Fintype A] (p : FD A) {x y : Ch A}
    (h : similar x y) : x.info p = y.info p :=
  le_antisymm (info_mono p h.1) (info_mono p h.2)

theorem agree_residual {x x' y y' : BC} (h : similar x x') (g : similar y y') :
    (x.pair y).residual fair = (x'.pair y').residual fair := by
  rw [residual,residual,agree_info fair (show similar (x.pair y) (x'.pair y') from
    ⟨pair_mono h.1 g.1,pair_mono h.2 g.2⟩)]

end Ch

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible)

structure Fixed where
  x : Messages ι
  y : Messages ι
  B : similar x (P.send Q y)
  D : similar y (receive x)

def Ψ (t : P.Fixed Q) := P.R Q t.y + P.V t.x - P.U t.y t.x

variable {P Q}
namespace Fixed
variable (t : P.Fixed Q)

theorem local_eq (i : ι) (q : Bool) :
    (if q then P.v Q t.y i else P.h t.y i) =
      ((t.x i q).pair (Row.out (t.x i) q)).residual fair := by
  rw [← P.send_full]
  exact Ch.agree_residual ⟨t.B.2 i q,t.B.1 i q⟩ ⟨t.D.1 i q,t.D.2 i q⟩

theorem h_eq (i : ι) :
    P.h t.y i = uAfter (t.x i false).spectrum (t.x i true).spectrum :=
  (t.local_eq i false).trans (Row.post_p _)

theorem v_eq (i : ι) :
    P.v Q t.y i = vAfter (t.x i false).spectrum (t.x i true).spectrum :=
  (t.local_eq i true).trans (Row.post_v _)

theorem cost_eq :
    P.Ψ Q t - P.H₀ = (∑ i, ((P.n i:ℝ) *
      totalCorrelation (t.x i false).spectrum (t.x i true).spectrum -
      (P.k i:ℝ)*P.h t.y i)) - P.G Q t.y := by
  have he : P.U t.y t.x = P.U (receive t.x) t.x :=
    le_antisymm (P.weigh_le fun i b ↦ Ch.gain_mono fair (t.D.1 i b) _)
      (P.weigh_le fun i b ↦ Ch.gain_mono fair (t.D.2 i b) _)
  rw [Ψ,site_identity,he,sum_sub_distrib,← P.check_identity]
  ring

def cert : FixedData (univ : Finset ι) (fun i ↦ P.n i) (fun i ↦ P.k i)
    (P.slack Q) P.H₀ (P.Ψ Q t) where
  μ i := (t.x i false).spectrum
  ν i := (t.x i true).spectrum
  h := P.h t.y
  G := P.G Q t.y
  hn i := Nat.cast_pos.mpr (P.n_pos i)
  hh := P.h_range _
  hu i := by rw [← t.h_eq];linarith only [(P.h_range t.y i).1]
  hc i := by rw [← t.h_eq];linarith only [(P.h_range t.y i).2]
  degree i := by rw [← t.h_eq];intro h;linarith
  entropy S _ := by
    have h := P.subset Q t.y S
    simp_rw [t.v_eq] at h
    exact h
  cost := t.cost_eq
end Fixed

end Layout
end
end Capacity

