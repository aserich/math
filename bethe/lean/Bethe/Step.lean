module
public import Bethe.Variance
public import Bethe.Orientation
public import Bethe.Smooth

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

/-- A reveal with the remaining free set F and current open pins H. -/
structure Step (G : Graph) where
  F : Finset G.E
  H : Finset G.E
  e : G.E
  fresh : e ∉ F
  unpinned : e ∉ H

abbrev Table (G : Graph) := Finset G.E → Finset G.E → ℝ

namespace Step

variable {G : Graph} (S : Step G) (M : Model G)
def before := insert S.e S.F
def after := insert S.e S.H
def p := M.chance S.F S.H S.e

theorem prob : UnitProb (S.p M) := M.chance_unit _ S.fresh

def jump (f : Table G) := f S.F S.after - f S.F S.H
def drop (f : Table G) :=
  f S.before S.H - avg (S.p M) (f S.F S.H) (f S.F S.after)

theorem drop_add (f g : Table G) :
    S.drop M (fun A B => f A B + g A B) = S.drop M f + S.drop M g := by unfold drop avg; ring

theorem drop_sub (f g : Table G) :
    S.drop M (fun A B => f A B - g A B) = S.drop M f - S.drop M g := by unfold drop avg; ring

theorem drop_const (z : ℝ) : S.drop M (fun _ _ => z) = 0 := by simp [drop]

theorem drop_mul (k : ℝ) (f : Table G) :
    S.drop M (fun A B => k * f A B) = k * S.drop M f := by unfold drop avg; ring

theorem drop_sum {X : Type} [Fintype X] (f : X → Table G) :
    S.drop M (fun A B => ∑ i, f i A B) = ∑ i, S.drop M (f i) := by
  simp only [drop,avg,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]

theorem split (f : Finset G.E → ℝ) :
    (M.law S.before S.H).E f = avg (S.p M) ((M.law S.F S.H).E f) ((M.law S.F S.after).E f) :=
  M.split_E _ S.fresh f

theorem drop_E (f : Finset G.E → ℝ) : S.drop M (fun A B => (M.law A B).E f) = 0 :=
  sub_eq_zero.mpr (S.split M f)

def siteJump (i : G.V) := S.jump (M.plusMean i)
def siteGain (i : G.V) := info (S.p M) (M.plusMean i S.F S.H) (M.plusMean i S.F S.after)
def sizeJump := S.jump (fun F H => (M.law F H).E Model.bitMass)
def totalJump := S.jump (fun F H => (M.law F H).E M.total)

theorem site_nn (i : G.V) : 0 ≤ S.siteJump M i :=
  sub_nonneg.mpr (M.pin_mono _ _ _ (M.clr_mono i))

theorem size_nn : 0 ≤ S.sizeJump M :=
  sub_nonneg.mpr (M.pin_mono _ _ _ (fun _ _ h => Nat.cast_le.mpr (card_le_card h)))

theorem total_eq : S.totalJump M = S.sizeJump M + ∑ i, S.siteJump M i := by
  unfold totalJump sizeJump siteJump jump Model.total Model.plusMean
  simp only [Dist.add,Dist.sum,sum_sub_distrib]
  ring

theorem total_nn : 0 ≤ S.totalJump M := by
  rw [total_eq]
  exact add_nonneg (S.size_nn M) (sum_nonneg fun _ _ => S.site_nn _ _)

theorem site_split (i : G.V) : M.plusMean i S.before S.H =
    avg (S.p M) (M.plusMean i S.F S.H) (M.plusMean i S.F S.after) :=
  S.split M (M.clr i)

theorem drop_site (i : G.V) :
    S.drop M (fun F H => h (M.plusMean i F H)) = S.siteGain M i := by
  rw [drop,site_split]; rfl

theorem gain_nn (i : G.V) : 0 ≤ S.siteGain M i :=
  info_nn (S.prob M) ((M.plus_allowed _ _ _).unit M.hc) ((M.plus_allowed _ _ _).unit M.hc)

theorem budget :
    S.drop M M.variance = S.p M * (1-S.p M) * S.totalJump M ^ 2 := by
  unfold drop Model.variance Dist.var totalJump jump
  rw [S.split,S.split]
  unfold avg;ring

theorem separated {η : ℝ} {R : ℕ} (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η)
    {i : G.V} (h : i ∉ G.ball (G.left S.e) (R+1)) :
    (R:ℝ) * S.siteJump M i ≤ (2*Model.coeff M.c/η) * S.totalJump M := by
  have hh := M.separator hη hη' hb (mt mem_ball.mpr h) S.F S.H
  rw [total_eq]
  exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (sum_nonneg fun i _ => S.site_nn M i)) (by have := M.coeff_pos; positivity))

end Step
end
end Bethe
