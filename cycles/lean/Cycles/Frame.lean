module
public import Cycles.Product

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real
open scoped Classical

/-- Balls and their rooted identifications. Permutations off the ball are immaterial. -/
structure Frame (I : Type) where
  B : ℕ → I → Finset I
  Iso : ℕ → I → I → Equiv.Perm I → Prop
  center : ∀ l i, i ∈ B l i
  grow : ∀ {i j l r s}, l+r ≤ s → j ∈ B l i → B r j ⊆ B s i
  refl : ∀ l i, Iso l i i (Equiv.refl _)
  inv : ∀ {l i j e}, Iso l i j e → Iso l j i e.symm
  comp : ∀ {l i j k e f}, Iso l i j e → Iso l j k f → Iso l i k (e.trans f)
  root : ∀ {l i j e}, Iso l i j e → e i = j
  ball : ∀ {l i j e}, Iso l i j e → ∀ x, e x ∈ B l j ↔ x ∈ B l i
  sub : ∀ {l r s i j e k}, Iso s i j e → l+r ≤ s → k ∈ B l i → Iso r k (e k) e

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Anchor (I : Type) [Fintype I] := Priority I × I

namespace Frame
variable (F : Frame I)

def Link (l : ℕ) (a b : Anchor I) (e : Equiv.Perm I) : Prop :=
  F.Iso l a.2 b.2 e ∧ ∀ i ∈ F.B l a.2, ∀ j ∈ F.B l a.2,
    b.1 (e i) < b.1 (e j) ↔ a.1 i < a.1 j

variable {F} {l m n : ℕ} {a b c : Anchor I} {e f : Equiv.Perm I}

omit [DecidableEq I] in
theorem link_id (F : Frame I) (l : ℕ) (a : Anchor I) : F.Link l a a (Equiv.refl I) :=
  ⟨F.refl _ _,fun _ _ _ _ => Iff.rfl⟩

omit [DecidableEq I] in
theorem Link.inv (h : F.Link l a b e) : F.Link l b a e.symm := by
  refine ⟨F.inv h.1,?_⟩
  intro i hi j hj
  have h' := h.2 _ ((F.ball (F.inv h.1) i).mpr hi) _ ((F.ball (F.inv h.1) j).mpr hj)
  simpa only [Equiv.apply_symm_apply] using h'.symm

omit [DecidableEq I] in
theorem Link.comp (h : F.Link l a b e) (k : F.Link l b c f) :
    F.Link l a c (e.trans f) :=
  ⟨F.comp h.1 k.1,fun i hi j hj =>
    (k.2 _ ((F.ball h.1 i).mpr hi) _ ((F.ball h.1 j).mpr hj)).trans (h.2 i hi j hj)⟩

omit [DecidableEq I] in
theorem Link.sub (h : F.Link n a b e) (hm : m+l ≤ n) {i : I} (hi : i ∈ F.B m a.2) :
    F.Link l (a.1,i) (b.1,e i) e :=
  ⟨F.sub h.1 hm hi,fun _ hx _ hy => h.2 _ (F.grow hm hi hx) _ (F.grow hm hi hy)⟩

omit [DecidableEq I] in
theorem Link.mono (h : F.Link n a b e) (hl : l ≤ n) : F.Link l a b e := by
  have h' := h.sub ((Nat.zero_add l).trans_le hl) (F.center 0 _)
  rwa [F.root h.1] at h'

omit [Fintype I] [DecidableEq I] in
theorem subset (F : Frame I) (hl : l ≤ n) (i : I) : F.B l i ⊆ F.B n i :=
  F.grow ((Nat.zero_add l).trans_le hl) (F.center 0 i)

variable (F l a) in
def Arrow := {z : Anchor I × Equiv.Perm I // F.Link l a z.1 z.2}

instance : Fintype (F.Arrow l a) := by unfold Arrow; infer_instance
instance : Nonempty (F.Arrow l a) := ⟨⟨(a,Equiv.refl I),link_id ..⟩⟩

def shift (h : F.Link l a b e) : F.Arrow l a ≃ F.Arrow l b where
  toFun z := ⟨(z.val.1,e.symm.trans z.val.2),h.inv.comp z.property⟩
  invFun z := ⟨(z.val.1,e.trans z.val.2),h.comp z.property⟩
  left_inv z := by apply Subtype.ext; simp [← Equiv.trans_assoc]
  right_inv z := by apply Subtype.ext; simp [← Equiv.trans_assoc]

def backward (F : Frame I) (l : ℕ) : Equiv.Perm (Σ a, F.Arrow l a) where
  toFun z := ⟨z.2.val.1,⟨(z.1,z.2.val.2.symm),z.2.property.inv⟩⟩
  invFun z := ⟨z.2.val.1,⟨(z.1,z.2.val.2.symm),z.2.property.inv⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem balance (F : Frame I) (l : ℕ) (f : Anchor I → ℝ) :
    ∑ a, (Dist.uniform (F.Arrow l a)).E (fun z => f z.val.1) = ∑ a, f a := by
  let g : (Σ a, F.Arrow l a) → ℝ :=
    fun z => (Fintype.card (F.Arrow l z.1) : ℝ)⁻¹ * f z.1
  have h := Equiv.sum_comp (backward F l) g
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro z _
    change (Fintype.card (F.Arrow l a) : ℝ)⁻¹ * f z.val.1 =
      (Fintype.card (F.Arrow l z.val.1) : ℝ)⁻¹ * f z.val.1
    rw [Fintype.card_congr (shift z.property)]
  · exact sum_congr rfl fun a _ => (Dist.uniform (F.Arrow l a)).const (f a)

end Frame
end
end Cycles
