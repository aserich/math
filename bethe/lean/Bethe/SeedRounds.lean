module
public import Bethe.SeedSchedule

@[expose] public section
namespace Bethe.Reveal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {I A : Type} [MeasurableSpace A]


namespace Schedule

/-- Revealing one seed which is still hidden cannot change the whole
set of inputs visible at this cut. -/
def Causal (R : Schedule I A) :=
  ∀ z i b j a, ¬R.mask i b z j →
    ∀ k, R.mask i b (Function.update z j a) k ↔ R.mask i b z k

end Schedule

/-- Priorities within a round are arbitrary measurable functions of
previous rounds. External tie breakers may be fixed first. -/
structure Rounds (I A B : Type) [MeasurableSpace A] [LinearOrder B] where
  phase : I → ℕ
  key : (I → A) → I → B
  measurable : ∀ i j, MeasurableSet {z | key z i < key z j}
  inj : ∀ z i j, phase i = phase j → key z i = key z j → i = j
  past : ∀ z r i, (∀ j, phase j < phase i → z j = r j) → key z i = key r i

namespace Rounds
variable {B : Type} [LinearOrder B] (U : Rounds I A B)
def rank (z : I → A) (i : I) := toLex (U.phase i,U.key z i)

theorem rank_eq (z : I → A) (i j : I) :
    U.rank z i < U.rank z j ↔ U.phase i < U.phase j ∨
      U.phase i = U.phase j ∧ U.key z i < U.key z j :=
  Prod.Lex.toLex_lt_toLex

theorem rank_inj (z : I → A) : Function.Injective (U.rank z) := by
  intro i j h
  have he := Prod.mk.inj (toLex.injective h)
  exact U.inj z _ _ he.1 he.2

theorem earlier (z : I → A) (i j k : I) (a : A) (hj : U.phase i ≤ U.phase j) :
    U.rank (Function.update z j a) k < U.rank (Function.update z j a) i ↔
      U.rank z k < U.rank z i := by
  rw [U.rank_eq,U.rank_eq]
  by_cases he : U.phase k = U.phase i
  · have hstep (l : I) (hl : U.phase l = U.phase i) :
        U.key (Function.update z j a) l = U.key z l := by
      apply U.past
      intro b hb
      exact Function.update_of_ne (show b ≠ j from fun hh => by
        rw [hh,hl] at hb; exact hj.not_gt hb) _ _
    rw [hstep k he,hstep i rfl]
  simp [he]

def order : Schedule I A where
  prior z i j := U.rank z i < U.rank z j
  meas i j := by
    by_cases h : U.phase i < U.phase j
    · simp [rank_eq,h]
    by_cases he : U.phase i = U.phase j
    · simpa only [rank_eq,h,he,lt_self_iff_false,eq_self,
        false_or,true_and] using U.measurable i j
    simp [rank_eq,h,he]
  ir z i := lt_irrefl _
  total z i j h := lt_or_gt_of_ne (fun e => h (U.rank_inj z e))
  trans z i j k := lt_trans
  fixed z i a j := U.earlier z i i j a le_rfl

theorem causal : U.order.Causal := by
  intro z i b j a h k
  have hj : U.phase i ≤ U.phase j := le_of_not_gt fun hh =>
    h (Or.inl ((U.rank_eq z j i).mpr (Or.inl hh)))
  exact or_congr (U.earlier z i j k a hj) Iff.rfl

end Rounds
end
end Bethe.Reveal
