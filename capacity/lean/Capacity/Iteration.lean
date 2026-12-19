module

public import Capacity.Complete

/-! Ordinary monotone density evolution is included in the limiting
fixed equations. One extra half update does not affect a limiting test. -/
@[expose] public section
namespace Capacity
open Filter Finset
noncomputable section

namespace Resolution

theorem drop_first (x : Stream) (hx : Monotone x) : Same x (fun n ↦ x (n+1)) := by
  intro z
  have hm := pair_mono hx (show Monotone (const z) from monotone_const)
  apply le_antisymm
  · exact le_ciInf fun n ↦ stage (pair x (const z)) (n+1)
  apply le_ciInf
  intro n
  exact (stage _ n).trans (Ch.residual_anti _ (hm (Nat.le_succ n)))

end Resolution

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι) (Q : Ch P.Visible)

def iterate : ℕ → Messages ι
  | 0 => Hbot ι
  | n+1 => P.send Q (receive (iterate n))

theorem improve : Monotone (P.iterate Q) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le _
  | succ n ih => exact P.send_mono Q (receive_mono ih)

def infiniteTree : P.Progressive Q where
  x := P.iterate Q
  y n := receive (P.iterate Q n)
  incX := P.improve Q
  incY := receive_mono.comp (P.improve Q)
  B i b := Resolution.drop_first (fun n ↦ P.iterate Q n i b)
    (fun _ _ h ↦ P.improve Q h i b)
  D _ _ _ := rfl

theorem tree_bound (S : Finset ι) (hs : ∀ S',P.slack Q S ≤ P.slack Q S') :
    P.H₀ + P.slack Q S ≤ (P.infiniteTree Q).cost :=
  (le_add_of_nonneg_right (sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
    ((P.infiniteTree Q).excess_nn i))).trans ((P.infiniteTree Q).lower S hs)

end Layout
end
end Capacity
