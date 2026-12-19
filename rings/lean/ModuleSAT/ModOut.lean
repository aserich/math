module
public import ModuleSAT.Matrix
public import ModuleSAT.Product

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {Z Z' : Batch G F k n m} {M' N' D' : ℕ → ℕ} {H J : AddSubgroup F}

def quotientMark (H : AddSubgroup F) (a : Mark G F k) : Mark G (F ⧸ H) k :=
  fun i => (QuotientAddGroup.mk' H).comp (a i)

def quotientRow (H : AddSubgroup F) (r : Row G F k n) : Row G (F ⧸ H) k n :=
  (quotientMark H r.1,r.2)

def reduced (H : AddSubgroup F) (Z : Batch G F k n m) := quotientRow H ∘ Z

def quotientLaw (w : Marks G F k) (H : AddSubgroup F) : Marks G (F ⧸ H) k :=
  w.image (quotientMark H)

section
omit [Finite G] [Finite F]

theorem quotient_ker (H : AddSubgroup F) (r : Row G F k n) :
    (lin (quotientRow H r)).ker = H.comap (lin r) := by
  ext x
  rw [AddMonoidHom.mem_ker,AddSubgroup.mem_comap,← QuotientAddGroup.eq_zero_iff,
    ← QuotientAddGroup.mk'_apply]
  change (∑ i, (QuotientAddGroup.mk' H) (r.1 i (x (r.2 i)))) = 0 ↔
    (QuotientAddGroup.mk' H) (∑ i, r.1 i (x (r.2 i))) = 0
  rw [map_sum]

theorem reduced_ker (H : AddSubgroup F) (Z : Batch G F k n m) :
    homogeneous (reduced H Z) = (box (Fin m) H).comap (mat Z) := by
  ext x
  simp only [homogeneous_eq,AddSubgroup.mem_iInf,reduced,Function.comp_apply,quotient_ker,
    AddSubgroup.mem_comap,mem_box,mat_apply]

theorem hom_inclusion (H : AddSubgroup F) (Z : Batch G F k n m) :
    homogeneous Z ≤ homogeneous (reduced H Z) := by
  rw [reduced_ker]
  exact (mat Z).ker_le_comap _

theorem reduced_cons (H : AddSubgroup F) (Z : Batch G F k n m) (r : Row G F k n) :
    homogeneous (reduced H (Fin.cons r Z)) =
    homogeneous (reduced H Z) ⊓ H.comap (lin r) := by
  rw [← quotient_ker,← homogeneous_cons]
  congr 1
  funext e
  cases e using Fin.cases <;> simp [reduced]

end

def deficit (H : AddSubgroup F) (Z : Batch G F k n m) :=
  loss (homogeneous Z) (homogeneous (reduced H Z)) (m * hsize H)

theorem deficit_cost (H : AddSubgroup F) (Z : Batch G F k n m) :
    deficit H Z = cost (box (Fin m) H) (mat Z).range := by
  rw [deficit,reduced_ker,homogeneous,← index_cost,← loss_eq_index,hsize_box,
    Nat.card_eq_fintype_card,Fintype.card_fin]

theorem deficit_zero (H : AddSubgroup F) (Z : Batch G F k n m) :
    deficit H Z = 0 ↔ box (Fin m) H ≤ (mat Z).range := by
  rw [deficit,reduced_ker,homogeneous,← loss_eq_zero (mat Z),hsize_box,
    Nat.card_eq_fintype_card,Fintype.card_fin]

theorem deficit_nn (H : AddSubgroup F) (Z : Batch G F k n m) : 0 ≤ deficit H Z := by
  rw [deficit_cost];exact cost_nonneg _ _

theorem deficit_count (H : AddSubgroup F) (Z : Batch G F k n m) :
    deficit H Z ≤ (misses (mat Z).range H).card * hsize H := by
  rw [deficit_cost];exact cost_misses _ _

omit [Finite F] in
theorem deficit_le (H : AddSubgroup F) (Z : Batch G F k n m) :
    deficit H Z ≤ m * hsize H :=
  sub_le_iff_le_add.mpr (add_le_add le_rfl (hsize_mono (hom_inclusion H Z)))

variable [NeZero n]

theorem quotient_sample (w : Marks G F k) (H : AddSubgroup F) (n : ℕ) [NeZero n] :
    (rowLaw w n).image (quotientRow H) = rowLaw (quotientLaw w H) n := by
  apply Dist.ext_E
  intro f
  simp only [rowLaw,quotientLaw,Dist.image_E,Dist.prod_E];rfl

theorem quotient_draws (w : Marks G F k) (H : AddSubgroup F) (m : ℕ) :
    (draws w n m).image (reduced H) = draws (quotientLaw w H) n m := by
  apply Dist.ext_E
  intro f
  rw [draws,draws,← quotient_sample,Dist.image_E,← iid_map];rfl

end
end ModuleSAT

