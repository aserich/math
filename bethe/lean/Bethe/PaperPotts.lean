module
public import Bethe.PaletteBP

@[expose] public section
namespace Bethe
noncomputable section
open PaletteCount
open scoped Classical

namespace PaletteCount
/-- The distinguished color is none. The competing alphabet is Option X.
The pair of beliefs may use an arbitrary unimodular extension of the law. -/
def values (T : Tree) (X : Type) [Fintype X] [DecidableEq X] : Set EReal :=
  {z | ∃ (S : Tree) (L : ℝ) (p : S.V → Option X → ℝ)
    (r : S.V → ℕ → Option X × Option X → ℝ),
    T.Same S ∧ S.Bounded L ∧ Decor S p r ∧ z = payoffTree S none p r}
end PaletteCount

namespace Paper
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Proposition 15 on arbitrary finite multigraphs. -/
theorem potts_finite {G : Graph} (M : Model G)
    (hX : (Fintype.card X : ℝ) = M.c) :
    IsGreatest (full X M) M.bethe :=
  PaletteCount.finite M hX

/-- Proposition 15 on arbitrary marked unimodular trees. -/
theorem potts_tree {T : Tree} {c W : ℝ} (hc : 0 < c)
    (hX : (Fintype.card X : ℝ) = c) (hW : T.Bounded W) :
    IsGreatest (PaletteCount.values T X) (T.bethe c : EReal) ∧
    ∃ (p : T.V → Option X → ℝ) (r : T.V → ℕ → Option X × Option X → ℝ)
      (u : T.V → ℕ → ℝ), Decor T p r ∧ Propagates T c p r u ∧
      payoffTree T none p r = (T.bethe c : EReal) := by
  obtain ⟨x,h⟩ := Tree.greatest_exists hc hW
  have hd := split_decor hc hX h.1.1
  have he := (split_value hc hX h.1.1).trans ((h.1.1.extended_max hc hW).mpr h.1)
  refine ⟨⟨⟨T,W,_,_,.refl T,hW,hd,he.symm⟩,?_⟩,
    ⟨_,_,_,hd,split_bp X hc h.1.1 (h.bp hc hW),he⟩⟩
  rintro z ⟨S,L,p,r,hs,hl,hp,rfl⟩
  rw [hs.bethe]
  exact tree_upper none hc (by simp [hX]) hl hp

end Paper
end
end Bethe
