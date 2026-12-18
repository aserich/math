module
public import UE.Outliers

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}
variable {d : Market k} {Y : Sample V M m k}

def couple (z w : V → A) (v) := (z v,w v)

omit [Fintype V] [DecidableEq V] [Nonempty V] [DecidableEq A] [Fintype A] [Nonempty A] in
theorem solves_pair (W : Rules A M k) (X : Sample V M m k) (z w : V → A) :
    solves W.pair X (couple z w) ↔ solves W X z ∧ solves W X w := by
  simp [solves,Rules.pair,doubled,couple,Function.comp_def,forall_and]

omit [DecidableEq A] [Nonempty A] [Nonempty V] in
theorem pair_sum (W : Rules A M k) (X : Sample V M m k) (F : (V → A × A) → ℝ) :
    ∑ y, mask (solves W.pair X y) * F y =
    ∑ z, ∑ w, mask (solves W X z) * mask (solves W X w) * F (couple z w) := by
  let e := (Equiv.arrowProdEquivProdArrow V (fun _ => A) (fun _ => A)).symm
  rw [← e.sum_comp (fun y => mask (solves W.pair X y) * F y),Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rw [show e (z,w) = couple z w from rfl,solves_pair,mask_and]

omit [DecidableEq A] [Nonempty A] [Nonempty V] in
theorem found_pair (W : Rules A M k) (X : Sample V M m k) :
    found W.pair X = found W X ^ 2 := by
  rw [found,found,sq,Finset.sum_mul]
  simpa only [mul_one,Finset.mul_sum] using
    pair_sum W X (fun _ => 1)

theorem surplus_pair (A : Type) [Fintype A] [Nonempty A] (n m : ℕ) :
    surplus (A × A) n m = surplus A n m ^ 2 := by
  rw [surplus,surplus,baseline,baseline,Fintype.card_prod,Nat.cast_mul,
    log_mul (by positivity) (by positivity),sq,← exp_add]
  congr 1;ring

omit [DecidableEq A] [Nonempty V] in
theorem normalized_pair (W : Rules A M k) (X : Sample V M m k) :
    normalized W.pair X = normalized W X ^ 2 := by
  rw [normalized,normalized,found_pair,surplus_pair,mul_pow]

omit [DecidableEq A] [Nonempty V] [Nonempty A] in
theorem slice_union (W : Rules A M k) (X : Sample V M m k)
    (F G H : (V → A) → Prop) (h : ∀ z, F z → G z ∨ H z) :
    sliceCount W F X ≤ sliceCount W G X + sliceCount W H X := by
  rw [sliceCount,sliceCount,sliceCount,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [← add_mul,← add_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (mask_nn _)) (exp_pos _).le
  by_cases hf : F z
  · rw [keep hf]
    rcases h z hf with hg|hh
    · rw [keep hg];exact le_add_of_nonneg_right (mask_nn _)
    rw [keep hh];exact le_add_of_nonneg_left (mask_nn _)
  rw [drop hf]
  exact add_nonneg (mask_nn _) (mask_nn _)

def risk (W : Rules A M k) (X : Sample V M m k) :=
  (normalized W X - 1)^2 +
    sliceCount W.pair (fun y => radius (Fintype.card V) < skew y) X

omit [DecidableEq A] in
theorem risk_nn (W : Rules A M k) (X : Sample V M m k) : 0 ≤ risk W X :=
  add_nonneg (sq_nonneg _) (slice_nn ..)

end
end UE

