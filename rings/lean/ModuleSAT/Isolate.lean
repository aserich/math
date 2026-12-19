module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace ModuleSAT
open Real Finset Fintype
noncomputable section

variable {E V G F : Type*} [DecidableEq E] [AddCommGroup F]

/-- An output subgroup contains the whole copy of J in position e. -/
def Good (I : AddSubgroup (E → F)) (J : AddSubgroup F) (e : E) : Prop :=
  ∀ y ∈ J, Pi.single e y ∈ I

def Covers (I : AddSubgroup (E → F)) (J : AddSubgroup F) : Prop :=
  ∀ y : E → F, (∀ e, y e ∈ J) → y ∈ I

theorem good_mono {I I' : AddSubgroup (E → F)} {J : AddSubgroup F} {e : E}
    (h : I ≤ I') (hg : Good I J e) : Good I' J e :=
  fun y hy => h (hg y hy)

theorem covers_good {I : AddSubgroup (E → F)} {J : AddSubgroup F}
    (h : Covers I J) (e : E) : Good I J e := by
  intro y hy
  refine h _ ?_
  intro f
  by_cases hf : f = e
  · subst f
    simpa
  · rw [Pi.single_eq_of_ne hf]
    exact J.zero_mem

variable [Fintype E]

theorem single_sum (y : E → F) : ∑ f, (Pi.single f (y f) : E → F) = y := by
  funext e
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single e]
  · exact Pi.single_eq_same e _
  · intro f _ hne
    exact Pi.single_eq_of_ne (Ne.symm hne) _
  · simp

theorem good_cover {I : AddSubgroup (E → F)} {J : AddSubgroup F}
    (h : ∀ e, Good I J e) : Covers I J := by
  intro y hy
  rw [← single_sum y]
  exact I.sum_mem fun e _ => h e _ (hy e)

/-- Correct a vector independently on all good rows. -/
theorem isolate {I : AddSubgroup (E → F)} {J : AddSubgroup F}
    (e : E) (y : E → F) (hy : y ∈ I)
    (hin : ∀ f, y f ∈ J) (hz : ∀ f, f ≠ e → ¬ Good I J f → y f = 0) :
    (Pi.single e (y e) : E → F) ∈ I := by
  have hrest : y - Pi.single e (y e) ∈ I := by
    rw [← single_sum (y - (Pi.single e (y e) : E → F))]
    apply I.sum_mem
    intro f _
    by_cases he : f = e
    · subst f
      simp
    rw [Pi.sub_apply, Pi.single_eq_of_ne he, sub_zero]
    by_cases hg : Good I J f
    · exact hg _ (hin f)
    · simp [hz f he hg]
  simpa using I.sub_mem hy hrest

/-- Solvability for every right side translated by one fixed assignment. -/
theorem shifted {A : Type*} [AddCommGroup A]
    (B : A →+ (E → F)) {J : AddSubgroup F}
    (h : ∀ e, Good B.range J e) (x : A) (b : E → F)
    (hb : ∀ e, b e - B x e ∈ J) : ∃ u, B u = b := by
  obtain ⟨v,hv⟩ := AddMonoidHom.mem_range.mp (good_cover h (b - B x) hb)
  exact ⟨v + x, by rw [map_add, hv, sub_add_cancel]⟩

omit [Fintype E] in
theorem missing_cover {I : AddSubgroup (E → F)} {J : AddSubgroup F}
    (e : E) (h : ¬ Good I J e) : ¬ Covers I J :=
  fun hc => h (covers_good hc e)

end
end ModuleSAT

