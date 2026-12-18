module
public import Bethe.OrdinaryBall
public import Bethe.ExtendedVariational

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

/-- Weak convergence of the uniformly rooted induced marked balls
to a tree law. At each radius one uses bounded continuous tests on
tree balls, extended by zero to the complementary open-and-closed set.
No separate sparsity or local acyclicity hypothesis. -/
def WeakLocal {G : ℕ → Graph} (M : ∀ n, Model (G n)) (T : Tree) :=
  ∀ (r : ℕ) (C : ℝ) (F : ∀ S : Tree, S.V → ℝ), Tree.BallTest r C F →
    Tendsto (fun n => (M n).ballTest r F) atTop (𝓝 (∫ v, F T v ∂T.μ))

variable {G : ℕ → Graph} {M : ∀ n, Model (G n)} {T : Tree} {c W : ℝ}

theorem WeakLocal.treeLike (h : WeakLocal M T) : TreeLike G := by
  intro r
  have ht := h r 1 (fun _ _ => 1)
    ⟨fun _ _ => by simp,fun _ => measurable_const,fun _ _ ε he =>
      ⟨1,one_pos,fun _ _ _ => by simpa using he⟩⟩
  simpa [Model.ball_one] using ht.const_sub 1

theorem TreeLike.test_error (h : TreeLike G) {r : ℕ} {C : ℝ} {F : ∀ T : Tree, T.V → ℝ}
    (hF : Tree.BallTest r C F) (M : ∀ n, Model (G n)) :
    Tendsto (fun n => (∫ v, F (M n).unroll v ∂(M n).unroll.μ) -
      (M n).ballTest r F) atTop (𝓝 0) := by
  have he := (h r).mul_const C
  rw [zero_mul] at he
  have hl := he.neg
  rw [neg_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl he
    (fun n => (abs_le.mp ((M n).ball_error hF)).1)
    (fun n => (abs_le.mp ((M n).ball_error hF)).2)

theorem WeakLocal.weak (h : WeakLocal M T) : T.Weak (fun n => (M n).unroll) := by
  intro r C F hF
  simpa only [sub_add_cancel,zero_add] using
    (h.treeLike.test_error hF M).add (h r C F hF)

theorem WeakLocal.sequence (h : WeakLocal M T)
    (hc : ∀ n, (M n).c = c) (hb : ∀ n, (M n).Marks W) (hW : T.Bounded W) :
    TreeSequence M T c W := ⟨hc,hb,hW,h.treeLike,h.weak.local W⟩

theorem TreeSequence.weakLocal (h : TreeSequence M T c W) : WeakLocal M T := by
  intro r C F hF
  have hh := h.converges.weak h.target (fun n => (M n).unroll_bounded (h.bounded n))
  simpa only [sub_sub_cancel,sub_zero] using
    (hh r C F hF).sub (h.acyclic.test_error hF M)

theorem WeakLocal.limits (h : WeakLocal M T)
    (hc : ∀ n, (M n).c = c) (hb : ∀ n, (M n).Marks W) (hW : T.Bounded W) :
    Tendsto (fun n => (M n).pressure) atTop (𝓝 (T.bethe c)) ∧
    Tendsto (fun n => (M n).bethe) atTop (𝓝 (T.bethe c)) ∧
    IsGreatest (T.allDecorations c) (T.bethe c : EReal) ∧
    IsGreatest (T.cavityDecorations c) (T.bethe c : EReal) := by
  have hs := h.sequence hc hb hW
  exact ⟨hs.limits.1,hs.limits.2,Tree.decoration_maxima hs.positive hW⟩

end
end Bethe
