module
public import Bethe.MarkovTurn
public import Bethe.GWPrefix

@[expose] public section
namespace Bethe.Tree.Markov
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Labels
variable {T : Tree} {c w a b t W p q : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

variable {v : T.V} {i j : ℕ} {l : List ℕ} {A : Words}
open Numbering (turn turn_back turn_visit)

theorem msample (T : Tree) (c : ℝ) (u : T.V → ℕ → ℝ) (v : T.V) (p : ℝ) (l : List ℕ) :
    Measurable fun z => sample T c u v p z l := by
  have he : (fun z => sample T c u v p z l) =
      fun z => if S T c u v p l z = 1 then true else false := by
    funext z;unfold S bit;cases sample T c u v p z l <;> norm_num
  rw [he];exact Measurable.ite (measurableSet_eq_fun (meas _ _ _ _ _ _) measurable_const)
    measurable_const measurable_const

theorem finite_eq {f h : Orchard ℝ → Coloring}
    (hf : ∀ l, Measurable fun z => f z l) (hh : ∀ l, Measurable fun z => h z l)
    (he : ∀ d : Coloring, law.real {z | ∀ l ∈ A, f z l = d l} =
      law.real {z | ∀ l ∈ A, h z l = d l}) :
    law.map (fun z => fun l : A => f z l) =
    law.map (fun z => fun l : A => h z l) := by
  have hc : ∀ (g : Orchard ℝ → Coloring), (∀ l, Measurable fun z => g z l) →
      ∀ a : A → Bool, (law.map (fun z => fun l : A => g z l)).real {a} =
        law.real {z | ∀ l ∈ A, g z l = (if hl : l ∈ A then a ⟨l,hl⟩ else false)} := by
    intro g hg a
    rw [measureReal_def,Measure.map_apply (Measurable.of_eval (fun l : A => hg l))
      (measurableSet_singleton a)]
    refine congrArg ENNReal.toReal (congrArg law (Set.ext fun z => ?_))
    change (fun l : A => g z l) = a ↔ _
    exact ⟨fun h l hl => by rw [dite_eq_left hl]; exact congrFun h ⟨l,hl⟩,
      fun h => funext fun l => by simpa only [dite_eq_left l.property] using h l.val l.property⟩
  apply ext_iff_measureReal_singleton.mpr
  intro a
  exact (hc _ hf a).trans ((he _).trans (hc _ hh a).symm)

theorem ball_closed (T : Tree) (v : T.V) (n : ℕ) :
    Closed (T.layers n v (T.ports v)) := by
  intro l i h
  rw [mem_layers] at h ⊢
  exact ⟨((T.visit_last v l i).mp h.1).1,by have hh := h.2; simp only [List.length_append,List.length_singleton] at hh; omega⟩

theorem turn_ball (hc : 0 < c) (hx : T.Trial c x) (hi : i ∈ T.ports v)
    (hv : Matched T c x u v) (ha : Closed A) (hl : ∀ l ∈ A, T.visits v l) (hh : [i] ∈ A) :
    law.map (fun z => fun l : A => sample T c u v (x v) z l) =
    law.map (fun z => fun l : A => sample T c u (T.move v i) (x (T.move v i)) z
      (turn i (T.back v i) l)) := by
  apply finite_eq (f:=sample T c u v (x v)) (h:=fun z l =>
    sample T c u (T.move v i) (x (T.move v i)) z (turn i (T.back v i) l))
    (msample _ _ _ _ _) (fun _ => msample _ _ _ _ _ _)
  intro d
  refine (turn_cylinder hc hx hi hv ha hl hh d).symm.trans ?_
  refine congrArg law.real (Set.ext fun z => ?_)
  constructor
  · intro h l h'
    have hh' := h _ (mem_image_of_mem (turn i (T.back v i)) h')
    rwa [Function.comp_apply,turn_back (hl l h')] at hh'
  intro h l h'
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h'
  rw [Function.comp_apply,turn_back (hl r hr)]
  exact h r hr

/-- Equality as measures on all spins of the tree. Re-index the
probability law based at the neighboring vertex back to the original
vertex set. -/
theorem reroot (hc : 0 < c) (hx : T.Trial c x) (hi : i ∈ T.ports v)
    (hv : Matched T c x u v) :
    law.map (fun z => fun l : T.Vertex v => sample T c u v (x v) z l) =
    law.map (fun z => fun l : T.Vertex v => sample T c u (T.move v i) (x (T.move v i)) z
      (turn i (T.back v i) l)) := by
  let f (z : Orchard ℝ) (l : T.Vertex v) := sample T c u v (x v) z l
  let g (z : Orchard ℝ) (l : T.Vertex v) :=
    sample T c u (T.move v i) (x (T.move v i)) z (turn i (T.back v i) l)
  have hf : Measurable f := Measurable.of_eval (fun _ => msample _ _ _ _ _ _)
  have hg : Measurable g := Measurable.of_eval (fun _ => msample _ _ _ _ _ _)
  let _ := map_prob law hf
  let P (I : Finset (T.Vertex v)) := (law.map f).map (I.restrict («π»:=fun _ => Bool))
  have hp : IsProjectiveLimit (law.map f) P := fun _ => rfl
  refine hp.unique (ν:=law.map g) (fun I => ?_)
  let n := I.sup (fun l => l.val.length) + 2
  let D := T.layers n v (T.ports v)
  have ha (l : I) : l.val.val ∈ D := (T.mem_layers _ _ _ _).mpr ⟨l.val.property,
    lt_of_le_of_lt (Finset.le_sup (f:=fun a : T.Vertex v => a.val.length) l.property)
      (Nat.lt_add_of_pos_right (by norm_num))⟩
  have hv' : ∀ l ∈ D, T.visits v l := fun l h => ((T.mem_layers _ _ _ l).mp h).1
  have hi' : [i] ∈ D := (T.mem_layers _ _ _ _).mpr ⟨⟨hi,trivial⟩,by simp [n]⟩
  let r (a : D → Bool) (l : I) := a ⟨_,ha l⟩
  have hr : Measurable r := Measurable.of_eval (fun l => measurable_pi_apply (⟨_,ha l⟩ : D))
  have he := congrArg (Measure.map r) (turn_ball hc hx hi hv (ball_closed T v n) hv' hi')
  rw [Measure.map_map hr (Measurable.of_eval (fun l => msample _ _ _ _ _ _)),
    Measure.map_map hr (Measurable.of_eval (fun l => msample _ _ _ _ _ _))] at he
  unfold P
  rw [Measure.map_map I.measurable_restrict hg,Measure.map_map I.measurable_restrict hf]
  exact he.symm

end
end Bethe.Tree.Markov
