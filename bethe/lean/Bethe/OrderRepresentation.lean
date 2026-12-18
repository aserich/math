module
public import Bethe.OrderInformation

@[expose] public section
namespace Bethe.OrderBall
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels

variable {T : Tree} {i r k : ℕ} {D : Scope} {τ : ℝ} {a : T.V × Ω}

theorem Rule.symmetric (R : Rule r) {X : T.Decor} {v : T.V} (hi : i ∈ T.ports v) :
    R.p (input X (T.move v i) (T.back v i)) = R.p (input X v i) := by
  apply R.invariant
  apply same_iff.mpr
  funext n
  apply observe_of_view (T.incidence _ _ hi) hi
  exact Scope.view_rev _ _ r hi

/-- Apply the *same* measurable rule on every edge of any tree. -/
def Rule.run (R : Rule r) (T : Tree) : T.Decision where
  p x i := R.p (input T.random x i)
  unit _ _ := R.range _
  zero _ _ h := R.zero _ h
  meas i := R.measurable.comp (minput T.random i)
  symm _ _ h := R.symmetric (T:=T.seeds) (X:=T.random) (v:=_) h

theorem Rule.run_reads (R : Rule r) (T : Tree) : (R.run T).Reads r := by
  obtain ⟨g,hg,hu,he⟩ := R.decide T
  exact ⟨g,hg,hu,fun u h => he ⟨u,h⟩⟩

def delivery (r : ℕ) (g : (ℕ → ℕ) → ℝ) (hg : Measurable g) : Rule r where
  p x := if x.1.1 = 0 then 0 else bounded (g (sequence r x))
  measurable := Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_const)
    measurable_const (mbounded.comp (hg.comp (msequence _)))
  invariant h := by rw [h.1.1,same_iff.mp h]
  range x := by split; exact ⟨le_rfl,zero_le_one⟩; exact bounded_unit _
  zero _ h := ite_eq_left h

def Agrees (F J : T.Decision) := ∀ x : T.V × Ω, ∀ i ∈ T.ports x.1, F.p x i = J.p x i

theorem represent {F : T.Decision} (h : F.Reads r) :
    ∃ R : Rule (r+1), Agrees F (R.run T) := by
  obtain ⟨u,hu,_,he⟩ := h
  have hm := hu.comp (forget (T:=T) (r:=r))
  obtain ⟨g,hg,hg'⟩ := hm.exists_eq_measurable_comp
  refine ⟨delivery _ g hg,?_⟩
  intro x i hi
  let z : Active T r := ⟨⟨x,i⟩,hi⟩
  have hh : F.p x i = g (sequence (r+1) (input T.random x i)) :=
    (he z.val z.property).symm.trans (congrFun hg' z)
  change F.p x i = if T.w x.1 i = 0 then 0 else bounded (g (sequence (r+1) (input T.random x i)))
  rw [← hh,bounded_eq (F.unit _ _)]
  split
  next h' => exact F.zero _ _ h'
  rfl

theorem locality {F : T.Decision} :
    F.Local ↔ ∃ r, ∃ R : Rule r, Agrees F (R.run T) := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r+1,represent h⟩
  rintro ⟨r,R,h⟩
  obtain ⟨g,hg,hu,he⟩ := R.run_reads T
  exact ⟨r,g,hg,hu,fun u v => (he u v).trans (h u.x u.i v).symm⟩

end
end Bethe.OrderBall
