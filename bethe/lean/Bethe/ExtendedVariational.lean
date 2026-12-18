module
public import Bethe.ExtendedBethe

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


def allDecorations (T : Tree) (c : ℝ) : Set EReal :=
  {z | ∃ (S : Tree) (L : ℝ) (x : S.V → ℝ),
    T.Same S ∧ S.Bounded L ∧ S.Trial c x ∧ z = S.extended c x}

def cavityDecorations (T : Tree) (c : ℝ) : Set EReal :=
  {z | ∃ (S : Tree) (L : ℝ) (x : S.V → ℝ) (u : S.V → ℕ → ℝ),
    T.Same S ∧ S.Bounded L ∧ S.Trial c x ∧ S.BP c x u ∧ z = S.extended c x}

/-- Both optimizations in Theorem 1 with the two integrals themselves
as objective, without any integrability condition on the edge term. -/
theorem decoration_maxima (hc : 0 < c) (hW : T.Bounded W) :
    IsGreatest (T.allDecorations c) (T.bethe c : EReal) ∧
    IsGreatest (T.cavityDecorations c) (T.bethe c : EReal) := by
  obtain ⟨x,hx⟩ := greatest_exists hc hW
  have he := ((hx.1.1.extended_max hc hW).mpr hx.1).symm
  have hu : (T.bethe c : EReal) ∈ upperBounds (T.allDecorations c) := by
    rintro z ⟨S,L,y,h,hL,hy,rfl⟩
    rw [h.bethe]
    exact hy.extended_le hc hL
  refine ⟨⟨⟨T,W,x,.refl T,hW,hx.1.1,he⟩,hu⟩,
    ⟨⟨T,W,x,_,.refl T,hW,hx.1.1,hx.bp hc hW,he⟩,?_⟩⟩
  rintro z ⟨S,L,y,_,h,hL,hy,_,h'⟩
  exact hu ⟨S,L,y,h,hL,hy,h'⟩

theorem deterministic_extended (hc : 0 < c) (hW : T.Bounded W) :
    ∃ F : ℕ → Rule c, ∀ S : Tree, T.Same S → ∀ {L : ℝ}, S.Bounded L →
      S.Trial c (Rule.limit F S) ∧ S.BP c (Rule.limit F S) (S.msg c (Rule.limit F S)) ∧
      S.extended c (Rule.limit F S) = (T.bethe c : EReal) ∧
      ∀ᵐ v ∂S.μ, Tendsto (fun n => (F n).run S v) atTop (𝓝 (Rule.limit F S v)) := by
  obtain ⟨F,hF⟩ := deterministic hc hW
  refine ⟨F,fun S h _ hL => ?_⟩
  obtain ⟨hx,hh⟩ := hF S h hL
  rw [h.bethe]
  exact ⟨hx.1.1,hx.bp hc hL,(hx.1.1.extended_max hc hL).mpr hx.1,hh⟩

def Decision.extended (F : T.Decision) (c : ℝ) :=
  extendedPair T.seeds.μ (F.gain c) (T.seeds.star F.pay)

def allRules (T : Tree) (c : ℝ) : Set EReal :=
  {z | ∃ F : T.Decision, F.Local ∧ z = F.extended c}

theorem Decision.extended_eq (F : T.Decision) (c : ℝ) (hi : F.finiteScore) :
    F.extended c = (F.value c : EReal) :=
  extendedPair_real _ hi (fun x => sum_nonpos fun i _ => F.pay_le x i)

theorem Decision.extended_bot (F : T.Decision) (c : ℝ) (hi : ¬ F.finiteScore) :
    F.extended c = ⊥ :=
  extendedPair_bottom _ (T.seeds.mstar F.mpay) (fun x => sum_nonpos fun i _ => F.pay_le x i) hi

/-- The order supremum includes every admissible local rule. -/
theorem extended_tree_identity (hc : 0 < c) (hW : T.Bounded W) :
    sSup (T.allRules c) = (T.bethe c : EReal) := by
  apply le_antisymm
  · apply sSup_le
    rintro z ⟨F,h,rfl⟩
    by_cases hi : F.finiteScore
    · rw [F.extended_eq _ hi]
      exact EReal.coe_le_coe_iff.mpr (h.upper hc hW hi)
    rw [F.extended_bot _ hi]
    exact bot_le
  by_contra! h
  obtain ⟨z,hz,hz'⟩ := EReal.exists_between_coe_real h
  apply not_le.mpr (EReal.coe_lt_coe_iff.mp hz')
  refine (order_lub hc hW).2 ?_
  rintro y ⟨F,h,hi,rfl⟩
  apply EReal.coe_le_coe_iff.mp
  rw [← F.extended_eq c hi]
  exact le_trans (le_sSup (s:=T.allRules c) ⟨F,h,rfl⟩) hz.le

theorem direct_variational_identity (hc : 0 < c) (hW : T.Bounded W) :
    IsGreatest (T.cavityDecorations c) (sSup (T.allRules c)) ∧
      sSup (T.allRules c) = sSup (T.allDecorations c) := by
  obtain ⟨h,h'⟩ := decoration_maxima hc hW
  rw [extended_tree_identity hc hW,h.csSup_eq]
  exact ⟨h',rfl⟩

end
end Bethe.Tree
