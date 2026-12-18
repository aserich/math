module
public import Bethe.Tokens
public import Bethe.Empirical

@[expose] public section
namespace Bethe.CM.Pattern
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {r : ℕ} (A : Pattern r) {W c : ℝ} {D : Data W} (K : Fields D) (P : Paint)


variable [D.Positive]

theorem root_probability (b : Bool) :
    (tokens D).real (A.cell P W (A.base b)) =
      freq D (A.deg (A.base b)) * siteProb K P (A.deg (A.base b)) (A.info (top b)).site := by
  rw [A.cell_root,tokens,measureReal_prod_prod,probReal_univ,mul_one,site_probability K]

theorem child_probability (e : A.Link) :
    (tokens D).real (A.cell P W e.val) =
      freq D (A.deg e.val) * siteProb K P (A.deg e.val) (A.info e.val).site *
        (D.mean⁻¹ * bondProb D P (A.info e.val).bond) := by
  rw [A.cell_child,tokens,measureReal_prod_prod,probReal_univ,one_mul,measureReal_prod_prod,
    tip_probability K _ _ _ _ (A.socket_lt e),Data.bonds,measureReal_prod_prod,probReal_univ,
    mul_one,bondProb]
  ring

theorem probability : (field D).real (A.cylinder P W) = A.chance K P := by
  change (copies Pos (tokens D)).real _ = _
  rw [cylinder,copies,product_prob _ Subtype.val_injective (A.cell_meas P W)]
  change (∏ v, (tokens D).real (A.cell P W v)) = _
  rw [A.prod_nodes,chance,paintMass,sitesMass,bondsMass,A.prod_nodes,A.prod_nodes]
  simp_rw [A.root_probability K P, A.child_probability K P,prod_mul_distrib]
  rw [prod_const,card_univ]
  ring!

end
end Bethe.CM.Pattern
