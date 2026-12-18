module
public import Bethe.RawContinuity

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

open Tree.Ball
variable {μ : Measure (Root c W)} [IsProbabilityMeasure μ] {A : Finset ℝ}
  {U : ℕ → Tree} {hc : 0 < c} {hW : 0 ≤ W} {D : Lens W}


variable {G : ℕ → Graph} {M : ∀ n, Model (G n)}

/-- Continuous tests of induced finite balls. The proposed limit is
any probability measure on countably indexed rooted trees. The reference
tree in the integrand only implements the *pointwise* ball evaluation. -/
def WeakBalls {G : ℕ → Graph} (M : ∀ n, Model (G n))
    (μ : Measure (Root c W)) (hc : 0 < c) (hW : 0 ≤ W) :=
  ∀ (r : ℕ) (C : ℝ) (F : ∀ T : Tree, T.V → ℝ), Tree.BallTest r C F →
    Tendsto (fun n => (M n).ballTest r F) atTop
      (𝓝 (∫ v, F (ambient hc hW).tree (point v) ∂μ))

def extendsLaw (μ : Measure (Root c W)) (L : Law c W) :=
  ∀ (P : Paint) (r : ℕ) (f : ℕ → ℝ), (∀ i, |f i| ≤ 1) →
    L.test P r f = ∫ v, f (v.1.code P r v.2) ∂μ

def values (μ : Measure (Root c W)) :=
  {z : EReal | ∃ L : Law c W, extendsLaw μ L ∧ z = L.objective}
def fixedValues (μ : Measure (Root c W)) :=
  {z : EReal | ∃ L : Law c W, extendsLaw μ L ∧ L.BP ∧ z = L.objective}

theorem WeakBalls.treeLike (h : WeakBalls M μ hc hW) : TreeLike G := by
  intro r
  have ht := h r 1 (fun _ _ => 1)
    ⟨fun _ _ => by simp,fun _ => measurable_const,fun _ _ ε he =>
      ⟨1,one_pos,fun _ _ _ => by simpa using he⟩⟩
  simpa [Model.ball_one] using ht.const_sub 1

theorem WeakBalls.weak (h : WeakBalls M μ hc hW) :
    Net.weak μ hc hW (fun n => (M n).unroll) := by
  intro r C F hF
  simpa only [sub_add_cancel,zero_add] using
    (h.treeLike.test_error hF M).add (h r C F hF)

theorem WeakBalls.unimodular (h : WeakBalls M μ hc hW) :
    ∃ L : Law c W, L.μ = μ.map (erase hc) := ⟨h.weak.law,rfl⟩

theorem weak.extends_iff (h : weak μ hc hW U) (L : Law c W) :
    extendsLaw μ L ↔ h.law.Same L := by
  have hh (P : Paint) (r : ℕ) (f : ℕ → ℝ) := (h.law.test_eq P r f).symm.trans (h.test P r f)
  exact ⟨fun e P r f hf => (hh _ _ _).trans (e P r f hf).symm,
    fun e P r f hf => (e P r f hf).symm.trans (hh _ _ _)⟩

theorem weak.values_eq (h : weak μ hc hW U) :
    values μ = h.law.decorations ∧ fixedValues μ = h.law.fixed := by
  simp only [values,fixedValues,Law.decorations,Law.fixed,h.extends_iff,and_self]

/-- Theorem 1 without assuming the mass transport property of a
local limit, a degree bound, or any moment of the degrees. The last
clause supplies a maximizing joint law carried by deterministic
measurable functions of the underlying rooted tree. -/
theorem WeakBalls.limits (h : WeakBalls M μ hc hW)
    (hp : ∀ n, (M n).c = c) (hb : ∀ n, (M n).Marks W) :
    ∃ B : ℝ, Tendsto (fun n => (M n).pressure) atTop (𝓝 B) ∧
      Tendsto (fun n => (M n).bethe) atTop (𝓝 B) ∧
      IsGreatest (values μ) (B : EReal) ∧ IsGreatest (fixedValues μ) (B : EReal) ∧
      ∃ (L : Law c W) (X : Assign c W), L.μ = μ.map (erase hc) ∧
        extendsLaw μ (X.applyLaw hc L) ∧ (X.applyLaw hc L).BP ∧
        (X.applyLaw hc L).objective = (B : EReal) := by
  have h' := h.weak
  have hn : TreeSequence M h'.law.tree c W :=
    ⟨hp,hb,h'.law.bounded,h.treeLike,h'.local⟩
  rw [h'.values_eq.1,h'.values_eq.2]
  obtain ⟨X,hx,hs,he⟩ := h'.law.attained hc
  exact ⟨_,hn.limits.1,hn.limits.2,(h'.law.maxima hc).1,(h'.law.maxima hc).2,
    h'.law,X,rfl,(h'.extends_iff _).mpr hx,hs,he⟩

end
end Bethe.Net
