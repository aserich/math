module
public import Bethe.PortTree

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


def code (a : Net c W) (P : Paint) : ℕ → ℕ → ℕ
  | 0, i => number (P.mark (a.b i),(a.near i).card)
  | r+1, i => number (code a P r i,bag (fun j : a.near i =>
      (P.mark (a.w i j.val),code a P r j.val)))

def equiv (a : Net c W) (z : Hue) (i : ℕ) : ↥(a.near i) ≃ ↥(a.ports z i) :=
  Equiv.ofBijective (fun j => ⟨a.rank z i j.val,port z j.property⟩)
    ⟨fun j k h => Subtype.ext (a.rank_inj z i j.property k.property (congrArg Subtype.val h)), by
      rintro ⟨p,hp⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact ⟨⟨j,hj⟩,rfl⟩⟩

def Iso.nearby (E : Iso a b) (hi : i ∈ E.dom) : ↥(a.near i) ≃ ↥(b.near (E.e i)) :=
  Equiv.ofBijective (fun j => ⟨E.e j.val,(E.edge hi (E.closed _ hi _ j.property)).mpr j.property⟩)
    ⟨fun j k h => Subtype.ext (E.local_inj hi j.property k.property (congrArg Subtype.val h)), by
      rintro ⟨p,hp⟩
      rw [← E.adj _ hi] at hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact ⟨⟨j,hj⟩,rfl⟩⟩

theorem Iso.code_eq (E : Iso a b) (P : Paint) (r : ℕ) (hi : i ∈ E.dom) :
    a.code P r i = b.code P r (E.e i) := by
  induction r generalizing i with
  | zero =>
    rw [code,code,E.field _ hi,← E.adj _ hi,card_image_of_injOn (E.local_inj hi)]
  | succ r ih =>
    rw [code,code,ih hi]
    refine congrArg number (Prod.ext rfl (bag_equiv.mpr ⟨E.nearby hi,fun j => ?_⟩))
    exact Prod.ext (congrArg P.mark (E.weight _ hi _ j.property)) (ih (E.closed _ hi _ j.property))

theorem same_code (h : a.near = b.near) (hb : a.b = b.b) (hw : a.w = b.w)
    (P : Paint) (r i : ℕ) : a.code P r i = b.code P r i := by
  induction r generalizing i with
  | zero => rw [code,code,h,hb]
  | succ r ih =>
    rw [code,code,ih i,hw]
    refine congrArg number (Prod.ext rfl ?_)
    have e : (fun j => (P.mark (b.w i j),a.code P r j)) =
        fun j => (P.mark (b.w i j),b.code P r j) := by funext j;rw [ih]
    exact congrArg₂ (fun (t : Finset ℕ) (f : ℕ → ℕ × ℕ) => bag (fun j : t => f j.val))
      (congrFun h i) e

namespace Law
variable (L : Law c W)

theorem code_eq (P : Paint) (r : ℕ) (a : Net c W) (z : Hue) (i : ℕ) :
    a.code P r i = L.tree.code P r (a.seen z i) := by
  induction r generalizing i with
  | zero =>
    erw [code,Tree.code]
    exact congrArg number (Prod.ext rfl (card_image_of_injOn (a.rank_inj z i)).symm)
  | succ r ih =>
    erw [code,Tree.code,ih i]
    refine congrArg number (Prod.ext rfl (bag_equiv.mpr ⟨a.equiv z i,fun j => ?_⟩))
    exact Prod.ext (congrArg P.mark (weight_rank z j.property).symm)
      ((ih j.val).trans (congrArg (L.tree.code P r) (State.step_to z j.property).symm))

def test (P : Paint) (r : ℕ) (f : ℕ → ℝ) :=
  ∫ s, f (s.1.code P r s.2) ∂L.μ

def Same (M : Law c W) := ∀ (P : Paint) (r : ℕ) (f : ℕ → ℝ),
  (∀ i, |f i| ≤ 1) → L.test P r f = M.test P r f

theorem test_eq (P : Paint) (r : ℕ) (f : ℕ → ℝ) :
    L.tree.test P r f = L.test P r f :=
  L.expect (meas_discrete f (L.tree.mcode P r)) fun a z i =>
    congrArg f (L.code_eq P r a z i).symm

theorem same_iff (M : Law c W) : L.Same M ↔ L.tree.Same M.tree := by
  unfold Same Tree.Same
  simp only [test_eq]

end Law
end
end Bethe.Net
