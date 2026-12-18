module
public import Bethe.OrderRepresentation
public import Bethe.RawTheorem

@[expose] public section
namespace Bethe.OrderBall
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels

variable {T : Tree} {i r k : ℕ} {D : Scope} {τ : ℝ} {a : T.V × Ω}


variable {F J : T.Decision} {c W : ℝ}

theorem Agrees.opened (h : Agrees F J) : F.opened = J.opened := by
  unfold Tree.Decision.opened Tree.prune
  congr 1
  funext x
  apply filter_congr
  intro i hi
  simp only [Tree.Decision.kept,h x i hi]

theorem Agrees.extended (h : Agrees F J) (c : ℝ) : F.extended c = J.extended c := by
  have he : T.seeds.star F.pay = T.seeds.star J.pay := by
    funext x
    apply sum_congr rfl
    intro i hi
    simp only [Tree.Decision.pay,h x i hi]
  have hi := congrArg (fun S : Tree => ∫ v, S.b v + S.correction c v ∂S.μ) h.opened
  unfold Tree.Decision.extended Tree.extendedPair
  rw [he]
  congr 2

def values (T : Tree) (c : ℝ) : Set EReal :=
  {z | ∃ r, ∃ R : Rule r, z = (R.run T).extended c}

theorem unrestricted (T : Tree) (c : ℝ) : values T c = T.allRules c := by
  ext z
  constructor
  · rintro ⟨r,R,rfl⟩
    exact ⟨R.run T,⟨r,R.run_reads T⟩,rfl⟩
  rintro ⟨F,hF,rfl⟩
  obtain ⟨r,R,h⟩ := locality.mp hF
  exact ⟨r,R,h.extended c⟩

theorem order_sup (hc : 0 < c) (hW : T.Bounded W) :
    sSup (values T c) = (T.bethe c : EReal) := by
  rw [unrestricted,Tree.extended_tree_identity hc hW]

/-- The order formula with the supremum literally over bounded-radius
Borel maps on unoriented edge balls. No port order is visible. -/
theorem order_formula (L : Net.Law c W) (hc : 0 < c) :
    sSup (values L.tree c) = sSup L.decorations := by
  rw [unrestricted]
  exact L.order_identity hc

end
end Bethe.OrderBall
