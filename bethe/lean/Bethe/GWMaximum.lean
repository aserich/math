module
public import Bethe.GWErase

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} {D : Data W} [D.Positive] {ξ : Law}

namespace Decor.Scheme
variable (S : Scheme D c ξ)

theorem code (P : Paint) (r : ℕ) (v : S.B.V) :
    S.B.tree.code P r v = D.limitTree.code P r (S.contract v) := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    refine Tree.code_intro (ih v) (Equiv.refl _) (fun _ => rfl) (fun i => ?_)
    exact (ih (S.B.move v i.val)).trans
      (congrArg (D.limitTree.code P r) (S.projected_move v i.val))

set_option synthInstance.maxSize 512 in
theorem same : S.B.tree.Same D.limitTree := by
  intro P r f _
  have hm := meas_discrete f (D.limitTree.mcode P r)
  refine Eq.trans ?_ (expectation S.contract_law hm)
  exact integral_congr_ae (Eventually.of_forall fun v => congrArg f (S.code P r v))

include S in
theorem below (hc : 0 < c) (h : D.R c ξ = ξ.μ) :
    D.J c ξ ≤ D.limitTree.bethe c + D.correction := by
  have he := Branch.Process.le S.B hc (S.process hc)
  rwa [S.exact_law hc h,S.same.bethe] at he

end Decor.Scheme

/-- Each fixed law extends to a consistent unimodular decoration
whose projection has exactly the specified marked tree law. -/
theorem decoration (hc : 0 < c) (h : D.R c ξ = ξ.μ) :
    ∃ (B : Branch D) (F : B.H → ℝ) (P : B.Process F c), B.tree.Same D.limitTree ∧ P.law = ξ := by
  obtain ⟨μ,hμ,ht,hs⟩ := Decor.whole h
  let S : Decor.Scheme D c ξ := {μ:=μ,tip:=ht,step:=hs}
  exact ⟨S.B,S.message,S.process hc,S.same,S.exact_law hc h⟩

namespace Data
variable (D)

/-- Theorem 8, distributional maximum. The hypothesis on the degree
law is only positivity and finiteness of the first moment. -/
theorem rde_maximum (hc : 0 < c) :
    IsGreatest (D.levels c) (D.limitTree.bethe c + D.correction) := by
  refine ⟨D.branches.attains hc,?_⟩
  rintro _ ⟨ξ,he,rfl⟩
  obtain ⟨B,F,h,hs,rfl⟩ := decoration hc he
  rw [← hs.bethe]
  exact Branch.Process.le B hc h

theorem maximizing_law (hc : 0 < c) :
    ∃ ξ : Law, D.R c ξ = ξ.μ ∧
      D.J c ξ = D.limitTree.bethe c + D.correction ∧
      ∀ η : Law, D.R c η = η.μ → D.J c η ≤ D.J c ξ := by
  obtain ⟨⟨ξ,he,hu⟩,hb⟩ := D.rde_maximum hc
  exact ⟨ξ,he,hu,fun η hη => (hb ⟨η,hη,rfl⟩).trans_eq hu.symm⟩

end Data
end
end Bethe.GW
