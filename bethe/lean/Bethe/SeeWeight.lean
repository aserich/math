module
public import Bethe.Question

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

variable {u v : T.Question r} {s₁ s₂ : Set (T.Question r)} {g : T.Question r → ℝ}
def Paint.threshold (a : ℝ) : Paint where
  mark x := if x < a then 1 else 0
  meas := Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  small := (Set.finite_singleton 0 |>.insert 1).subset (by
    rintro _ ⟨x,rfl⟩;dsimp only;split <;> simp)

theorem Paint.threshold_eq {x y : ℝ}
    (h : (Paint.threshold a).mark x = (Paint.threshold a).mark y) : x < a ↔ y < a := by
  by_cases hx : x < a <;> by_cases hy : y < a <;> simp [Paint.threshold,hx,hy] at h ⊢

namespace Tree.Question

theorem seen_weight (h : u.see D = v.see D) :
    D.P.mark u.weight = D.P.mark v.weight := Scope.own_weight (X:=T.random) (Y:=T.random) (v:=u.x) (u:=v.x) h

theorem threshold (a : ℝ) (h : u.see (.plain (.threshold a)) = v.see (.plain (.threshold a))) :
    u.weight < a ↔ v.weight < a := Paint.threshold_eq (seen_weight h)

theorem mweight (T : Tree) (r : ℕ) : Measurable (weight (T:=T) (r:=r)) :=
  measurable_of_Iio fun a => event ⟨.plain (.threshold a),fun _ _ h => threshold a h⟩

theorem make_plan (D : Scope) (hs : (Set.range g).Finite) (hu : ∀ u, UnitProb (g u))
    (h : ∀ u ∈ s₁, ∀ v ∈ s₁, u.see D = v.see D → g u = g v) :
    ∃ B : Plan, B.r = r ∧ ∀ u ∈ s₁, u.signal B = g u := by
  let f (i : ℕ) := if t : ∃ u ∈ s₁, u.see D = i then g t.choose else 0
  have hf (i : ℕ) : UnitProb (f i) := by
    unfold f
    split
    · exact hu _
    exact ⟨le_rfl,zero_le_one⟩
  have hr : (Set.range f).Finite := by
    apply (hs.insert 0).subset
    rintro _ ⟨i,rfl⟩
    unfold f;split
    · exact .inr (Set.mem_range_self _)
    exact .inl rfl
  refine ⟨⟨D,r,f,hf,hr⟩,rfl,fun u hx => ?_⟩
  change f (u.see D) = g u
  have ht : ∃ v ∈ s₁, v.see D = u.see D := ⟨u,hx,rfl⟩
  rw [show f (u.see D) = g ht.choose by unfold f;rw [dite_eq_left ht]]
  exact h _ ht.choose_spec.1 u hx ht.choose_spec.2

end Tree.Question
namespace Plan
variable (B : Plan)

theorem use_reads (T : Tree) (ha : 0 < a) : (B.use T ha).Reads B.r := by
  refine ⟨fun u => if u.weight < a then 0 else u.signal B,
    Measurable.ite (measurableSet_lt (Question.mweight _ _) measurable_const)
      measurable_const (Question.signal_read _ le_rfl),fun u => ?_,fun _ _ => rfl⟩
  dsimp only
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact B.unit _

theorem use_agrees (T : Tree) (ha : 0 < a) : ∃ C : Plan, C.agrees (B.use T ha) := by
  let g (u : T.Question B.r) := if u.weight < a then (0:ℝ) else u.signal B
  have hs : (Set.range g).Finite := by
    apply (B.small.insert 0).subset
    rintro _ ⟨u,rfl⟩
    unfold g
    split
    · exact .inl rfl
    exact .inr (Set.mem_range_self _)
  have hu (u) : UnitProb (g u) := (B.use T ha).unit u.x u.i
  let D := Scope.plain (.threshold a)
  have he (u v : T.Question B.r) (h : u.see (B.D.join D) = v.see (B.D.join D)) : g u = g v := by
    have hh := Question.threshold a (u:=u) (v:=v) ((B.D.right D).view h)
    unfold g
    simp only [hh]
    exact congrArg (fun p => if v.weight < a then (0:ℝ) else p)
      (congrArg B.f ((B.D.left D).view h))
  obtain ⟨C,_,hc⟩ := Question.make_plan (s₁:=Set.univ) (B.D.join D) hs hu
    (fun u _ v _ h => he u v h)
  exact ⟨C,fun x i _ => (hc ⟨x,i⟩ trivial).symm⟩

theorem use_upper (ha : 0 < a) (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (hk : 0 < k) :
    (B.use T ha).short c k ≤ T.bethe c := by
  obtain ⟨C,h⟩ := B.use_agrees T ha
  exact h.upper hc hW hd (B.use_int ha hW hd) hk

end Plan
end
end Bethe
