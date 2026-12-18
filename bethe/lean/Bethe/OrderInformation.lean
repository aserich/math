module
public import Bethe.OrderCompare

@[expose] public section
namespace Bethe.OrderBall
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels

variable {T : Tree} {i r k : ℕ} {D : Scope} {τ : ℝ} {a : T.V × Ω}

abbrev Active (T : Tree) (r : ℕ) := {u : T.Question r // u.valid}

def data (u : Active T r) := input T.random u.val.x u.val.i

theorem data_observe (D : Scope) :
    Measurable fun u : Active T r => observe D r (data u) := by
  intro E _
  let f (z : ℕ) := ∃ u : Active T r, u.val.see D = z ∧ observe D r (data u) ∈ E
  refine ⟨{v | f (v.see D)},Tree.Question.event ⟨D,fun u v he => by simp only [Set.mem_ofPred,he]⟩,?_⟩
  ext u
  change f (u.val.see D) ↔ observe D r (data u) ∈ E
  refine ⟨?_,fun h => ⟨u,rfl,h⟩⟩
  rintro ⟨v,hv,he⟩
  have hh : observe D r (data v) = observe D r (data u) :=
    observe_of_view (T:=T.seeds) (S:=T.seeds) (X:=T.random) (Y:=T.random)
      (a:=v.val.x) (b:=u.val.x) (i:=v.val.i) (j:=u.val.i) v.property u.property hv
  rwa [← hh]

theorem data_sequence : Measurable fun u : Active T r => sequence r (data u) :=
  Measurable.of_eval fun n => data_observe (lens n)

def full (u : Active T r) := sequence (r+1) (data u)

theorem forget :
    Measurable[MeasurableSpace.comap (full (T:=T) (r:=r)) inferInstance]
      (fun u : Active T r => u.val) := by
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map]
  apply MeasurableSpace.generateFrom_le
  rintro E ⟨D,hD⟩
  let A := {n | ∃ u : Active T r, observe D (r+1) (data u) = n ∧ u.val ∈ E}
  obtain ⟨B,hB,he⟩ := descend (r:=r+1)
    ((Set.to_countable A).measurableSet.preimage (mobserve D (r+1))) fun h => by
      simp only [Set.mem_preimage,h.observe_eq]
  refine ⟨B,hB,?_⟩
  ext u
  change sequence (r+1) (data u) ∈ B ↔ u.val ∈ E
  rw [← Set.mem_preimage,he]
  change observe D (r+1) (data u) ∈ A ↔ _
  refine ⟨?_,fun hh => ⟨u,rfl,hh⟩⟩
  rintro ⟨v,hv,hv'⟩
  have ht : v.val.see D = u.val.see D :=
    view_of_observe (T:=T.seeds) (S:=T.seeds) (X:=T.random) (Y:=T.random)
      (a:=v.val.x) (b:=u.val.x) (i:=v.val.i) (j:=u.val.i) v.property u.property hv
  exact (hD _ _ ht).mp hv'

def bounded (y : ℝ) := max 0 (min 1 y)

theorem bounded_unit (y : ℝ) : UnitProb (bounded y) :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem mbounded : Measurable bounded := measurable_const.max (measurable_const.min measurable_id)

theorem bounded_eq {y : ℝ} (h : UnitProb y) : bounded y = y := by
  rw [bounded,min_eq_right h.2,max_eq_right h.1]

theorem Rule.decide (R : Rule r) (T : Tree) :
    ∃ g : T.Question r → ℝ, Measurable g ∧ (∀ u, UnitProb (g u)) ∧
      ∀ u : Active T r, g u.val = R.p (data u) := by
  obtain ⟨f,hf,he⟩ := factor R.measurable R.invariant
  have hm : Measurable fun u : Active T r => R.p (data u) := by
    rw [he];exact hf.comp data_sequence
  obtain ⟨g,hg,hg'⟩ := hm.exists_eq_measurable_comp
  refine ⟨bounded ∘ g,mbounded.comp hg,fun _ => bounded_unit _,fun u => ?_⟩
  have hu : R.p (data u) = g u.val := congrFun hg' u
  rw [Function.comp_apply,← hu,bounded_eq (R.range _)]

end
end Bethe.OrderBall
