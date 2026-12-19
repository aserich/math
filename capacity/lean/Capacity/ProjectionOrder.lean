module

public import Capacity.Gate

/-! Marginal information on a subtuple, and restriction to incoming
messages at just the distinguished bit. -/

@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Ch
variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C]
variable (p : FD A) (s : A → B) (x : Ch A)

omit [Fintype A] in
theorem see_pair (f : A → B) (g : A → C) :
    (see f).pair (see g) ≤ see (fun a ↦ (f a,g a)) ∧
    see (fun a ↦ (f a,g a)) ≤ (see f).pair (see g) := by
  have he : (see f).pair (see g) = see (fun a ↦ (f a,g a)) := by
    refine congrArg (fun q : A → FD (B × C) ↦ Ch.mk (B × C) q)
      (show (fun a ↦ (FD.pure (f a)).tensor (FD.pure (g a))) =
        (fun a ↦ FD.pure (f a,g a)) from ?_)
    funext a
    apply FD.ext_E
    simp
  rw [he]
  exact ⟨le_rfl,le_rfl⟩

omit [Fintype A] in
theorem see_of {f : A → B} {g : A → C} (h : C → B) (hh : ∀ a, h (g a) = f a) :
    see f ≤ see g := by
  apply proj h
  intro a v
  change B → ℝ at v
  change (FD.pure (f a)).E v = (FD.pure (g a)).E (fun c ↦ v (h c))
  rw [FD.pure_E,FD.pure_E,hh]

omit [Fintype A] in
theorem assoc_le {x y z : Ch A} :
    x.pair (y.pair z) ≤ (x.pair y).pair z := by
  apply proj (x:=x.pair (y.pair z)) (y:=(x.pair y).pair z) (fun w ↦ (w.1.1,(w.1.2,w.2)))
  intro a v
  simp only [pair_E]

theorem gain_pair (u v : Ch A) :
    (u.pair v).gain p x ≤ u.gain p x + v.gain p x := by
  have hc := info_mono p (assoc_le (x:=x) (y:=u) (z:=v))
  have hg := gain_anti p (left x u) v
  unfold gain at *
  linarith

variable [Fintype I] [DecidableEq I]

theorem gain_vector (t : I → A → B₂) :
    (see (fun a i ↦ t i a)).gain p x ≤ ∑ i,(see (t i)).gain p x := by
  let f (s : Finset I) (a : A) (i : I) := if i ∈ s then t i a else 0
  have hs (r : Finset I) : (see (f r)).gain p x ≤ ∑ i ∈ r,(see (t i)).gain p x := by
    induction r using Finset.induction_on with
    | empty =>
      have he : see (f ∅) ≤ null A := by
        apply proj (fun _ _ ↦ 0)
        intro a v
        change (I → B₂) → ℝ at v
        change (FD.pure (f ∅ a)).E v = (FD.pure ()).E (fun _ ↦ v (fun _ ↦ 0))
        simp [f]
      simpa only [sum_empty,null_gain] using! gain_mono p he x
    | @insert j r hj ih =>
      have he : see (f (insert j r)) ≤ (see (t j)).pair (see (f r)) := by
        refine le_trans (see_of (fun z i ↦ if i = j then z.1 else z.2 i) ?_)
          (see_pair (t j) (f r)).2
        intro a
        funext i
        by_cases e : i = j
        · simp [f,e]
        simp [f,e]
      rw [sum_insert hj]
      exact (gain_mono p he x).trans ((gain_pair p x _ _).trans (add_le_add_right ih _))
  simpa only [f,mem_univ,ite_true] using hs univ

theorem focus_pull (e : Ch B) (hs : ∀ b,0 < p.map s b) :
    focus p s (pull s e) = e := by
  have h : (fun b ↦ (p.fibre s b).bind (fun a ↦ e.law (s a))) = e.law := by
    funext b
    apply FD.ext_E
    intro f
    rw [FD.bind_E,← (p.fibre s b).const ((e.law b).E f)]
    exact FD.agree_pos _ fun a ha ↦ by rw [p.fibre_pos s (hs b) ha]
  exact congrArg (fun k : B → FD e.Y ↦ Ch.mk e.Y k) h

variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype A] in
/-- Restricting a product to an injection of its coordinates discards data. -/
theorem all_keep (u : I → Ch A) (e : J → I) (he : Function.Injective e) :
    all (fun j ↦ u (e j)) ≤ all u := by
  apply proj (x:=all (fun j ↦ u (e j))) (y:=all u) (fun y j ↦ y (e j))
  intro a f
  change ((j : J) → (u (e j)).Y) → ℝ at f
  let p := fun i ↦ (u i).law a
  change (FD.pi (fun j ↦ p (e j))).E f = (FD.pi p).E (fun y ↦ f (fun j ↦ y (e j)))
  classical
  let d : J ≃ {i : I // ∃ j,e j=i} := Equiv.ofInjective e he
  let r := fun j : {i : I // ∃ j,e j=i} ↦ p j
  have h1 := FD.pi_restrict p (fun i ↦ ∃ j,e j=i)
  have h2 := FD.pi_relabel r d
  have hx : (FD.pi (fun j ↦ p (e j))) =
      (FD.pi p).map (fun y j ↦ y (e j)) := by
    refine h2.symm.trans ?_
    have hh : (FD.pi p).map (fun y (i : {i : I // ∃ j,e j=i}) ↦ y i) = FD.pi r := h1
    exact (congrArg (fun z ↦ FD.map z (fun y j ↦ y (d j))) hh.symm).trans
      (FD.map_map (FD.pi p) (fun y (i : {i : I // ∃ j,e j=i}) ↦ y i) (fun y j ↦ y (d j)))
  rw [hx,FD.map_E]

theorem cavity_keep (L : Ch A) (t : I → A → B₂) (u : I → BC) (i : I)
    (ht : p.map (t i) = fair)
    (e : J → {j // j ≠ i}) (he : Function.Injective e)
    (hs : ∀ j, t (e j) = t i) :
    all (fun j ↦ u (e j)) ≤ cavity L t u p i := by
  have hh : ∀ b, 0 < (p.map (t i)) b := by rw [ht]; exact FD.unif_pos
  rw [← focus_pull p (t i) (all fun j ↦ u (e j)) hh]
  apply focus_mono
  have hm := all_keep (fun j : {j // j ≠ i} ↦ input t u j) e he
  have ha : (fun j ↦ input t u (e j)) = fun j ↦ pull (t i) (u (e j)) :=
    funext fun j ↦ by rw [input,hs]
  rw [ha] at hm
  exact le_trans hm (right _ _)

end Ch
end
end Capacity

