module
public import Sockets.Deck

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}

variable {t : X → T} {u : Y → T}

/-- Complete any compatible list of disjoint assignments by swaps. -/
theorem fill [Fintype I] (t : X → T) {i j : I → X}
    (hi : Function.Injective i) (hj : Function.Injective j) (he : ∀ a, t (i a) = t (j a)) :
    ∃ e : Deck t, ∀ a, e.val (i a) = j a := by
  classical
  suffices ∀ s : Finset I, ∃ e : Deck t, ∀ a ∈ s, e.val (i a) = j a by
    obtain ⟨e,h⟩ := this univ
    exact ⟨e,fun a => h a (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨e,h⟩ := ih
    have hu := (keeps e (i a)).trans (he a)
    refine ⟨trade hu * e,?_⟩
    intro b hb
    rw [deck_mul]
    rcases mem_insert.mp hb with rfl | hb
    · exact trade_first hu
    have hn : b ≠ a := fun g => ha (g ▸ hb)
    rw [trade_off hu (e.val.injective.ne (hi.ne hn)) (by rw [h _ hb];exact hj.ne hn)]
    exact h _ hb

structure Includes (t : X → T) (u : Y → T) where
  use : X ↪ Y
  same : ∀ i, u (use i) = t i

variable [Fintype X]

namespace Includes
variable (v w : Includes t u)

theorem lift (g : Deck t) : ∃ f : Deck u, ∀ x, f.val (v.use x) = v.use (g.val x) :=
  fill u v.use.injective (v.use.injective.comp g.val.injective)
    fun x => (v.same x).trans ((keeps g x).symm.trans (v.same _).symm)

theorem contract (e : Deck u) :
    ∃ f : Deck t, ∀ x y, e.val (w.use x) = v.use y → f.val x = y := by
  classical
  let R := {z : X × X // e.val (w.use z.1) = v.use z.2}
  let i : R → X := fun z => z.val.1
  let j : R → X := fun z => z.val.2
  have hi : Function.Injective i := fun x y h => Subtype.ext (Prod.ext h
    (v.use.injective (x.property.symm.trans ((congrArg (fun z => e.val (w.use z)) h).trans y.property))))
  have hj : Function.Injective j := fun x y h => Subtype.ext (Prod.ext
    (w.use.injective (e.val.injective (x.property.trans ((congrArg v.use h).trans y.property.symm)))) h)
  obtain ⟨f,h⟩ := fill t hi hj (fun z =>
    (w.same _).symm.trans ((keeps e _).symm.trans ((congrArg u z.property).trans (v.same _))))
  exact ⟨f,fun x y hxy => h ⟨(x,y),hxy⟩⟩


variable [Fintype Y]

/-- Rotate both assignments by a uniform small permutation on the common
    targets. Each marginal is uniform, and every common pair is retained. -/
theorem couple : ∃ p : Selection.Dist (Deck t × Deck u),
    (∀ F, p.E (fun z => F z.1) = (shuffle t).E F) ∧
    (∀ H, p.E (fun z => H z.2) = (shuffle u).E H) ∧
    ∀ z, p z ≠ 0 → ∀ x y, z.2.val (w.use x) = v.use y → z.1.val x = y := by
  choose L hL using v.lift
  choose D hD using v.contract w
  let f (z : Deck u × Deck t) := (z.2 * D z.1,L z.2 * z.1)
  let r := (shuffle u).prod (shuffle t)
  refine ⟨r.image f,?_,?_,?_⟩
  · intro F
    rw [Selection.Dist.image_E,Selection.Dist.prod_E]
    exact ((shuffle u).eq (g := fun _ => (shuffle t).E F)
      (fun z => mean_right (D z) F)).trans ((shuffle u).const _)
  · intro H
    rw [Selection.Dist.image_E,Selection.Dist.prod_E]
    change (shuffle u).E (fun z => (shuffle t).E fun g => H (L g * z)) = _
    rw [Selection.Dist.swap]
    exact ((shuffle t).eq (g := fun _ => (shuffle u).E H)
      (fun z => mean_left (L z) H)).trans ((shuffle t).const _)
  intro z hz
  have hr : z ∈ Set.range f := by
    by_contra hn
    classical
    have hh := r.image_E f (fun w => if w = z then 1 else 0)
    have ht : ∀ x, f x ≠ z := fun x h => hn ⟨x,h⟩
    exact hz (by simpa [ht,Selection.Dist.E,mul_ite] using hh)
  obtain ⟨⟨e,g⟩,rfl⟩ := hr
  intro x y he
  change (L g).val (e.val (w.use x)) = v.use y at he
  have hh : e.val (w.use x) = v.use ((g⁻¹).val y) := (L g).val.injective (by
    rw [he,hL,deck_inv'])
  change g.val ((D e).val x) = y
  rw [hD e x _ hh,deck_inv']

end Includes

end
end Profiles

