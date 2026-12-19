module
public import Planting.Assignments

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d : ℕ} {G : Graph n m} {E : Finset (Finset (Fin m))}

/-- Deviation of two independent uniform r-factors. The numerator uses
the number of edges in the first factor and not the second. -/
def factorError (r k : ℕ) (E : Family m) :=
  (∑ A ∈ possible r E, ∑ B ∈ possible r E,
    |(k:ℝ)*(A \ B).card/E.card - (r:ℝ)*(k-r:ℝ)/k|) / (factors r E)^2

def edgeError (r k : ℕ) (E : Family m) :=
  if (possible r E).Nonempty then
    (∑ a ∈ E, (av (possible r E) (fun A => if a ∈ A then 1 else 0) - (r:ℝ)/k)^2) / E.card
  else 0

theorem pack_size (hi : Function.Injective (row G)) : (pack G).card = n := by
  rw [pack,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem over_pairs (X : Batch r s d) {e : Wire X} (he : e ∈ keep X) :
    factorError r (r+s) (pack (adj e)) = Statement.pairError r e := by
  have hi := (mem_retained.mp he).2
  rw [factorError,pack_size hi,factors_eq X he]
  simp only [Statement.pairError, Statement.socket_eq X, compatible_adj X he]
  simp_rw [sum_possible hi,off_subedges hi]

theorem marginal (hi : Function.Injective (row G)) (i : Fin n) (r : ℕ) :
    av (possible r (pack G)) (fun A => if row G i ∈ A then 1 else 0) =
      av (assignments r G) (fun x => liftBit x i) := by
  rw [av,av,sum_possible hi,← image_possible hi,card_image_of_injective _ (subedges_injective hi)]
  simp [subedges_hit hi,liftBit]

theorem over_edges (X : Batch r s d) {e : Wire X} (he : e ∈ keep X) :
    edgeError r (r+s) (pack (adj e)) = Statement.siteError r e := by
  have hi := (mem_retained.mp he).2
  simp only [Statement.siteError,compatible_adj X he]
  have hn : (possible r (pack (adj e))).Nonempty ↔ (assignments r (adj e)).Nonempty := by
    rw [← image_possible hi,image_nonempty]
  rw [edgeError,pack_size hi,if_congr hn rfl rfl]
  split
  · congr 1
    rw [show pack (adj e) = univ.image (row (adj e)) from rfl,sum_image hi.injOn]
    exact sum_congr rfl fun i _ => by rw [← marginal hi i r]; rfl
  exact rfl

end
end Occupy.Dual
