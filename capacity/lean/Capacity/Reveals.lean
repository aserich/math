module

public import Capacity.Flatten

/-! Side observations on the computation tree of a fixed matching.
They are allowed to depend on the entire matching before bits are drawn. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Ch

theorem mistake_min (x : BC) :
    x.mistake = (∑ y,min (x.law 0 y) (x.law 1 y))/2 := by
  rw [mistake,FD.fair_E,FD.E,FD.E,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases h : x.law 0 y < x.law 1 y
  · simp [decideBit,h,min_eq_left h.le]
  simp [decideBit,h,min_eq_right (not_lt.mp h)]

theorem mistake_anti {x y : BC} (h : x ≤ y) : y.mistake ≤ x.mistake := by
  obtain ⟨k,hk⟩ := h
  rw [mistake_min,mistake_min,hk,hk]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have he (v : y.Y) : min (y.law 0 v) (y.law 1 v) =
      ∑ u,min (y.law 0 v) (y.law 1 v) * k v u := by
    rw [← mul_sum,(k v).total,mul_one]
  conv_lhs => arg 2;ext v;rw [he v]
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  rw [FD.bind_apply,FD.bind_apply,FD.E,FD.E]
  apply le_min
  · exact sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) ((k v).nn _)
  exact sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (min_le_right _ _) ((k v).nn _)

theorem site_refines {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (p : FD A) (t : A → B₂) (s : I → A → B₂) {L L' : Ch A} {x x' : I → BC}
    (hl : L ≤ L') (hx : x ≤ x') :
    focus p t (held L s x) ≤ focus p t (held L' s x') :=
  focus_mono p t (pair_mono hl (all_mono fun j ↦ pull_mono (s j) (hx j)))

end Ch

namespace Net
variable {ι : Type} (N : Net ι)

abbrev TreeList := N.Loc → (i : ι) → Bool → N.P.Label i → BC

structure Reveal where
  vis : N.Loc → N.P.Visible → N.P.Visible
  hid : N.Loc → N.P.Punct → B₂ → B₂

def blank : N.Reveal := ⟨fun _ _ ↦ 0,fun _ _ _ ↦ 0⟩

namespace Reveal
variable {N} (S : N.Reveal)

def allow (w : N.Sheet) : N.Screen := by
  classical
  exact ⟨fun l v ↦ Decidable.decide (S.vis l v = S.vis l (w l).1),
    fun l j v ↦ Decidable.decide (S.hid l j v = S.hid l j ((w l).2 j))⟩

theorem blank_allow (N : Net ι) (w : N.Sheet) : N.blank.allow w = N.bare := by
  simp [blank,allow,bare]

variable (K : N.Keys)

def incoming (x : N.TreeList) : N.TreeList := fun l i q a ↦
  let u := N.reverse K i q (l,a)
  x u.1 i q u.2

def rows (x : N.TreeList) : N.TreeList := fun l i q a ↦
  Ch.check fun j : {p : Port // p ≠ (q,a.2)} ↦
    incoming K x l i j.val.1 (a.1,j.val.2)

def answers (x : N.TreeList) : N.TreeList := fun l i q a ↦
  let u := N.forward K i q (l,a)
  rows K x u.1 i q u.2

theorem answers_mono {x z : N.TreeList} (h : x ≤ z) : answers K x ≤ answers K z := by
  intro l i q a
  exact Ch.check_mono fun j ↦ h _ _ _ _

def hidden (l : N.Loc) (j : N.P.Punct) := Ch.see (S.hid l j)

def hiddenAt (y : N.TreeList) (l : N.Loc) (i : ι) (m : Fin (N.P.k i)) (j : N.P.Inner) :=
  Ch.focus fair id (Ch.held (S.hidden l ⟨i,m⟩) (fun _ : {k : N.P.Inner // k ≠ j} ↦ id)
    (fun k ↦ y l i false ((N.P.split i).symm (m,k.val))))

variable [Fintype ι] [DecidableEq ι] (Q : Ch N.P.Visible)

def visible (l : N.Loc) := Q.pair (Ch.see (S.vis l))

def visibleAt (y : N.TreeList) (l : N.Loc) (j : N.P.VPort) :=
  Ch.focus N.P.prior (N.P.read j) (Ch.held (S.visible Q l)
    (fun k : {k : N.P.VPort // k ≠ j} ↦ N.P.read k)
    (fun k ↦ y l k.val.1.1 true (k.val.1.2,k.val.2)))

def tree : ℕ → N.TreeList
  | 0 => fun l _ _ _ ↦ if N.F.free l.1 then Ch.null B₂ else Ch.full B₂
  | t+1 => fun l i q a ↦
    let y := answers K (tree t)
    if N.F.free l.1 then
      if q then S.visibleAt Q y l (N.P.socket i a)
      else S.hiddenAt y l i (N.P.split i a).1 (N.P.split i a).2
    else Ch.full B₂

theorem refines (t : ℕ) : N.blank.tree K Q t ≤ S.tree K Q t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have hy := answers_mono K ih
    intro l i q a
    simp only [tree]
    split
    · split
      · exact Ch.site_refines _ _ _ (Ch.pair_mono le_rfl
          (Ch.see_of (fun _ ↦ 0) (fun _ ↦ rfl))) (fun _ ↦ hy _ _ _ _)
      exact Ch.site_refines _ _ _ (Ch.see_of (fun _ ↦ 0) (fun _ ↦ rfl))
        (fun _ ↦ hy _ _ _ _)
    exact le_rfl

end Reveal
end Net
end
end Capacity

