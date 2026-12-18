module
public import Bethe.PairTheta
public import Bethe.RawEquivalent
public import Bethe.ShiftedWitness

@[expose] public section
namespace Bethe.Paper
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W t : ℝ}


open Net

/-! Theorems 1 and 2 in terms of ordinary rooted networks. The restriction
on the underlying law tests *all* invariant Borel events. A root and its
component are the only visible part of a sample. We write c = q - 1. -/

variable (hc : 0 < c) (μ : Measure (Root c W)) (L : Law c W)

def trials := {v : EReal | ∃ M : Law c W, SameUnderlying hc μ M.μ ∧ v = M.objective}

def solutions := {v : EReal | ∃ M : Law c W, SameUnderlying hc μ M.μ ∧ M.BP ∧ v = M.objective}

def B := sSup (trials hc μ)

theorem trials_eq : trials hc L.μ = L.decorations := by
  ext v
  simp only [trials, Law.decorations, Set.mem_ofPred, Law.same_iff_underlying hc]

theorem solutions_eq : solutions hc L.μ = L.fixed := by
  ext v
  simp only [solutions, Law.fixed, Set.mem_ofPred, Law.same_iff_underlying hc]

theorem B_eq : B hc L.μ = L.bethe := congrArg sSup (trials_eq hc L)

/-- Theorem 1, attainment and the message constraint. The witness is a
measurable function of the underlying tree. Its messages solve the
equations at every vertex of the component almost surely. -/
theorem maximizer :
    IsGreatest (trials hc L.μ) (B hc L.μ) ∧ IsGreatest (solutions hc L.μ) (B hc L.μ) ∧
    ∃ X : Assign c W, SameUnderlying hc L.μ (X.applyLaw hc L).μ ∧
      (X.applyLaw hc L).BP ∧ (X.applyLaw hc L).objective = B hc L.μ := by
  rw [trials_eq,solutions_eq,B_eq,L.bethe_eq hc]
  obtain ⟨X,hx,hb,he⟩ := L.attained hc
  exact ⟨(L.maxima hc).1,(L.maxima hc).2,X,(Law.same_iff_underlying hc).mp hx,hb,he⟩

theorem same_symm {μ ν : Measure (Root c W)} (h : SameUnderlying hc μ ν) :
    SameUnderlying hc ν μ := fun E hE he => (h E hE he).symm

/-- Theorem 1, equation (1.6). No degree moment or transport property
is required of the proposed weak limit. The limit is finite. -/
theorem limits [IsProbabilityMeasure μ] {G : ℕ → Graph} {M : ∀ n, Model (G n)}
    (hp : ∀ n, (M n).c = c) (hb : ∀ n, (M n).Marks W) (hW : 0 ≤ W)
    (h : WeakBalls M μ hc hW) :
    ∃ b : ℝ, B hc μ = (b : EReal) ∧
      Tendsto (fun n => (M n).pressure) atTop (𝓝 b) ∧
      Tendsto (fun n => (M n).bethe) atTop (𝓝 b) ∧
      IsGreatest (trials hc μ) (b:EReal) ∧ IsGreatest (solutions hc μ) (b:EReal) ∧
      ∃ (L : Law c W) (X : Assign c W), L.μ = μ.map (erase hc) ∧
        SameUnderlying hc μ (X.applyLaw hc L).μ ∧ (X.applyLaw hc L).BP ∧
        (X.applyLaw hc L).objective = (b:EReal) := by
  obtain ⟨b,hp',hb',hm,hs,L',X,hL,hX,hbX,he⟩ := h.limits hp hb
  have heq (J : Law c W) : SameUnderlying hc μ J.μ ↔ extendsLaw μ J :=
    (Iff.intro (same_symm hc) (same_symm hc)).trans
      h.weak.extends_iff_underlying.symm
  have hn : trials hc μ = values μ := by
    simp only [trials,values,heq]
  have hf : solutions hc μ = fixedValues μ := by
    simp only [solutions,fixedValues,heq]
  rw [B,hn,hf]
  exact ⟨b,hm.csSup_eq,hp',hb',hm,hs,L',X,hL,(heq _).mpr hX,hbX,he⟩

/-- The differentiability clause of Theorem 1. Compare any two maximizers
above a fixed law, for both types of decoration. For vertex marginals
neither competitor has to supply any directed messages. -/
theorem uniqueness (ht : 0 < t) (hd : DifferentiableAt ℝ L.curve t)
    {A D : Law c W} (hA : SameUnderlying hc L.μ A.μ) (hD : SameUnderlying hc L.μ D.μ)
    (ha : A.tilted t = (L.curve t : EReal)) (hd' : D.tilted t = (L.curve t : EReal)) :
    (∀ E, MeasurableSet E → VertexEvent E → A.μ E = D.μ E) ∧
    (A.BPAt t → D.BPAt t → ∀ E, MeasurableSet E → FullEvent E → A.μ E = D.μ E) := by
  have he : L.curve = A.curve := by
    rw [L.curve_eq hc,A.curve_eq hc]
    exact ((L.same_iff A).mp ((Law.same_iff_underlying hc).mpr hA)).curve c
  have hs : A.Same D := (Law.same_iff_underlying hc).mpr fun E hm hu =>
    (hA E hm hu).symm.trans (hD E hm hu)
  rw [he] at hd ha hd'
  exact ⟨fun _ => Law.unique_law hc ht hd.hasDerivAt hs ha hd',
    fun h₁ h₂ _ => Law.unique_messages hc ht hd.hasDerivAt hs ha hd' h₁ h₂⟩

/-- Theorem 2, equation (1.10). Open components and labels are taken on
the original network. The values of rules can include minus infinity. -/
theorem order_identity :
    sSup {v : EReal | ∃ r, ∃ p : OrderBall.Rule r, v = Bond.Direct.V p L} = B hc L.μ :=
  (Bond.Direct.formula L hc).trans (B_eq hc L).symm

end
end Bethe.Paper
