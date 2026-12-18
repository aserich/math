module
public import Bethe.WordDecoration
public import Bethe.OrderValues

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable {T S : Tree} {c W : ℝ} {G : ℕ → Graph} {M : ∀ n, Model (G n)}

def primary (hc : 0 < c) (hW : T.Bounded W) : Numbering.Data T c W :=
  ⟨hW,fun _ => 1,⟨measurable_const,fun _ => one_allowed hc⟩,fun _ _ => 0,
    fun _ => measurable_const⟩

/-- An ordinary unimodular law for a measured port presentation.
Its state is an indexed tree with the root at the empty address. -/
def ordinary (hc : 0 < c) (hW : T.Bounded W) := (primary hc hW).law

theorem ordinary_same (hc : 0 < c) (hW : T.Bounded W) :
    (ordinary hc hW).tree.Same T := (primary hc hW).same

theorem Same.local_tests (h : T.Same S) (hT : T.Bounded W) (hS : S.Bounded W) :
    WeakLocal M T ↔ WeakLocal M S := by
  have he (r : ℕ) (C : ℝ) (F : ∀ T : Tree, T.V → ℝ) (hF : BallTest r C F) :=
    tendsto_nhds_unique (((same_iff_weak hT hS).mp h) r C F hF) tendsto_const_nhds
  exact ⟨fun h r C F hF => (he r C F hF) ▸ h r C F hF,
    fun h r C F hF => (he r C F hF).symm ▸ h r C F hF⟩

theorem ordinary_iff (hc : 0 < c) (hW : T.Bounded W) :
    Net.WeakBalls M (ordinary hc hW).μ hc hW.1 ↔ WeakLocal M T :=
  ((ordinary hc hW).weak_iff hc hW.1).symm.trans
    ((ordinary_same hc hW).local_tests (ordinary hc hW).bounded hW)

theorem ordinary_value (hc : 0 < c) (hW : T.Bounded W) :
    (ordinary hc hW).bethe = (T.bethe c : EReal) := by
  rw [Net.Law.bethe_eq _ hc,(ordinary_same hc hW).bethe]

theorem ordinary_order (hc : 0 < c) (hW : T.Bounded W) :
    sSup (OrderBall.values T c) = (ordinary hc hW).bethe := by
  rw [OrderBall.order_sup hc hW,ordinary_value]

theorem ordinary_decoration {x : T.V → ℝ} {u : T.V → ℕ → ℝ}
    (hc : 0 < c) (hW : T.Bounded W) (hx : T.Trial c x) (hb : T.BP c x u) :
    ∃ L : Net.Law c W, Net.SameUnderlying hc L.μ (ordinary hc hW).μ ∧
      L.BP ∧ L.objective = T.extended c x := by
  let A : Numbering.Data T c W := ⟨hW,x,hx,u,hb.solved.meas⟩
  have hs : A.law.tree.Same (ordinary hc hW).tree := A.same.trans (ordinary_same hc hW).symm
  exact ⟨A.law,(Net.Law.same_iff_underlying hc).mp ((A.law.same_iff _).mpr hs),
    A.cavity hb,A.objective hc⟩

end
end Bethe.Tree
