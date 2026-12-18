module
public import Bethe.SampleTypes

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {d r s : ℕ} {P : Paint} {Q : Palette} {δ c W : ℝ}
    {I : Type} [Fintype I] {v : I → T.V}

abbrev Stub (T : Tree) {I : Type} (v : I → T.V) := Σ j : I, ↥(T.ports (v j))
abbrev Triple := ℕ × ℕ × ℕ

def kind (T : Tree) (P : Paint) (r : ℕ) (u : T.V) (i : ℕ) : Triple :=
  (T.code P r u,P.mark (T.w u i),T.code P r (T.move u i))
def mirror (z : Triple) : Triple := (z.2.2,z.2.1,z.1)

theorem kind_rev (u : T.V) (i : ℕ) (hi : i ∈ T.ports u) :
    T.flip (T.kind P r) u i = mirror (T.kind P r u i) := by
  rw [flip,kind,T.same u i hi,T.reverse u i hi]; rfl

theorem kind_known (T : Tree) (P : Paint) (r : ℕ) (f : Triple → ℕ) :
    T.Known P (r+1) (T.star (fun u i => f (T.kind P r u i))) := by
  intro u w he
  refine star_match he fun i _ j _ h₁ h₂ => ?_
  rw [kind,kind,h₁,h₂,(code_step.mp he).1]

theorem kind_measure (T : Tree) (P : Paint) (r : ℕ) (i : ℕ) :
    Measurable fun u => T.kind P r u i :=
  (T.mcode P r).prodMk ((P.meas.comp (T.mw i)).prodMk ((T.mcode P r).comp (T.mm i)))

def kind_count (T : Tree) (P : Paint) (r : ℕ) (z : Triple) (g : Triple → Triple) (u : T.V) :=
  T.star (fun v i => if g (T.kind P r v i) = z then (1:ℕ) else 0) u

theorem kind_balance (hf : T.FiniteMean) (P : Paint) (r : ℕ) (z : Triple) :
    (∫ u, (T.kind_count P r z id u:ℝ) ∂T.μ) =
    (∫ u, (T.kind_count P r z mirror u:ℝ) ∂T.μ) := by
  let f (u : T.V) (i : ℕ) : ℝ := if T.kind P r u i = z then 1 else 0
  have hm i : Measurable fun u => f u i :=
    meas_discrete (fun a => if a = z then (1:ℝ) else 0) (T.kind_measure P r i)
  have he := T.transport (L:=1) hf f hm (fun _ _ _ => by unfold f;split <;> simp)
  have hu (u : T.V) : (T.kind_count P r z id u:ℝ) = T.star f u := by
    simp [kind_count,star,f]
  have hw (u : T.V) : (T.kind_count P r z mirror u:ℝ) = T.star (T.flip f) u := by
    simp only [kind_count,star,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    apply sum_congr rfl
    intro i hi
    rw [← kind_rev u i hi];rfl
  simp only [hu,hw,he]

def stubType (P : Paint) (r : ℕ) (v : I → T.V) (e : T.Stub v) :=
  T.kind P r (v e.1) e.2.val

theorem count_stubs (g : Triple → Triple) (z : Triple) :
    (bag (g ∘ stubType P r v)).count z = ∑ j, T.kind_count P r z g (v j) := by
  rw [count_bag,Fintype.card_subtype,card_filter,Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [kind_count,star,← sum_attach (T.ports (v j))]
  rfl

def Paired (P : Paint) (r : ℕ) (v : I → T.V) (e : Equiv.Perm (T.Stub v)) :=
  ∀ z, stubType P r v (e z) = mirror (stubType P r v z)

theorem Models.pair (hf : T.FiniteMean) (h : T.Models P (r+1) δ v) :
    ∃ e, Paired P r v e := by
  have he : bag (mirror ∘ stubType P r v) = bag (id ∘ stubType P r v) := by
    refine Multiset.ext.mpr fun z => ?_
    rw [count_stubs,count_stubs]
    exact h.1 _ _ (T.kind_known P r (fun y => if mirror y = z then 1 else 0))
      (T.kind_known P r (fun y => if id y = z then 1 else 0)) (kind_balance hf P r z).symm
  obtain ⟨e,he⟩ := bag_equiv.mp he
  exact ⟨e,fun z => (he z).symm⟩

end
end Bethe.Tree
