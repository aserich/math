module
public import Bethe.AlignedClusters

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Cube Bethe.Graph.Span
open scoped Classical

variable {G : Graph} {m : ℕ} [NeZero m] (σ : G.Sheets m)
  {c : ℝ} {b : G.V → ℝ} {w : G.E → ℝ}

/-- The cover inequality for partition functions. -/
theorem lift_Z (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    (G.lift σ).Z c (b ∘ Prod.fst) (w ∘ Prod.fst) ≤ (G.Z c b w) ^ m := by
  let W := (G.lift σ).weight c (b ∘ Prod.fst) (w ∘ Prod.fst)
  let U := G.weight c b w
  have hw' : 0 ≤ (w ∘ Prod.fst : (G.lift σ).E → ℝ) := fun z => hw z.1
  have hl : LSM (fun X => W (flat X)) := fun X Y =>
    weight_cube (G:=G.lift σ) hc (b:=b ∘ Prod.fst) (fun z => hb z.1) hw'
      (Function.uncurry X) (Function.uncurry Y)
  have h := ruozzi (fun X => W (flat X)) (fun _ x => U (mask x)) (m:=m)
    (fun _ => weight_nn hc _ hw' _) hl (fun _ _ => weight_nn hc _ hw _)
    (layer_weights σ hc hb hw)
  rw [Equiv.sum_comp flat W,Equiv.sum_comp mask U,prod_const,card_univ,
    Fintype.card_fin] at h
  exact h

/-- Equation (cover comparison), for arbitrary finite sheet number and
permutations, with distinct base labels even for parallel edges or loops. -/
theorem cover_upper (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    coverP c b w σ ≤ G.P c b w := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
  have h := Real.log_le_log (Z_pos (G:=G.lift σ) (w:=w ∘ Prod.fst) hc (b ∘ Prod.fst) (fun z => hw z.1)) (lift_Z σ hc hb hw)
  rw [Real.log_pow] at h
  rw [coverP,P,P,lift_n]
  have hs : (∑ e : (G.lift σ).E, log (1+(w ∘ Prod.fst) e)) =
      m * ∑ e, log (1+w e) := by
    simp [lift,Fintype.sum_prod_type,Finset.mul_sum]
  rw [hs,mul_comm G.n]
  refine (div_le_div_of_nonneg_right (sub_le_sub h (le_refl _))
    (mul_pos hp G.n_pos).le).trans_eq ?_
  rw [← mul_sub,mul_div_mul_left _ _ hp.ne']

end
end Bethe.Graph
