module
public import Bethe.Tokens

@[expose] public section
namespace Bethe.CM.Env
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {W : ℝ} (D : Data W) [D.Positive]


def project (x : Orchard (Token W)) : D.branches.V :=
  ((x []).1,fun j => D.fresh.view (fun l => (x (j::l)).2))

def view (z : Env W) (b : Bool) : D.branches.V :=
  project D (fun l => z (b,l.reverse))

def branch (z : Env W) (u : Pos) (j : ℕ) : D.fresh.C :=
  fun l => (z (u.1,l.reverse ++ j::u.2)).2

theorem project_law :
    MeasurePreserving (project D) (copies (List ℕ) (tokens D)) D.branches.vertices := by
  have ha : MeasurePreserving Prod.fst (tokens D) D.sites := measurePreserving_fst
  have hb : MeasurePreserving Prod.snd (tokens D) (D.bonds.prod D.palm) := measurePreserving_snd
  exact (ha.prod (run (D.fresh.law.comp (run hb (List ℕ))) ℕ)).comp
    (Orchard.product (tokens D))

def reversePos (u : Pos) : Pos := (u.1,u.2.reverse)
theorem reverse_inj : Function.Injective reversePos :=
  Function.LeftInverse.injective (g:=reversePos) (fun u => by simp [reversePos])

theorem views :
    MeasurePreserving (view D) (field D) (copies Bool D.branches.vertices) := by
  have ha : MeasurePreserving (fun z : Env W => z ∘ reversePos) (field D) (field D) :=
    ⟨Measurable.of_eval (fun u => measurable_pi_apply _),
      Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ => tokens D) reverse_inj⟩
  exact (run (project_law D) Bool).comp ((regroup Bool (List ℕ) (tokens D)).comp ha)

theorem view_child (z : Env W) (b : Bool) (j : ℕ) :
    (view D z b).2 j = D.fresh.view (branch D z (top b) j) := by
  change D.fresh.view (fun l => (z (b,(j::l).reverse)).2) = _
  congr 1
  funext l
  simp [branch,top]

theorem branch_at (z : Env W) (u : Pos) (j : ℕ) :
    (D.fresh.view (branch D z u j)).1 = (z (nextPos u j)).2.1 ∧
    D.branches.tip (D.fresh.view (branch D z u j)).2 = (z (nextPos u j)).2.2 := ⟨rfl,rfl⟩

theorem branch_child (z : Env W) (u : Pos) (j k : ℕ) :
    D.branches.limbs (D.fresh.view (branch D z u j)).2 k =
    D.fresh.view (branch D z (nextPos u j) k) := by
  change D.fresh.view (fun l => branch D z u j (k::l)) = _
  congr 1
  funext l
  simp [branch,nextPos]

end
end Bethe.CM.Env
