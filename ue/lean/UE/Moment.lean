module
public import UE.Window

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

open scoped Classical

def found (W : Rules A M k) (X : Sample V M m k) :=
  ∑ z, mask (solves W X z)

def normalized (W : Rules A M k) (X : Sample V M m k) :=
  found W X * surplus A (Fintype.card V) m

def sliceCount (W : Rules A M k) (F : (V → A) → Prop) (X : Sample V M m k) :=
  ∑ z, mask (F z) * mask (solves W X z) * surplus A (Fintype.card V) m

def bias (W : Rules A M k) (m : ℕ) (z : V → A) :=
  (Fintype.card A * W.phi (empirical z)) ^ m

def paid (W : Rules A M k) (G : Table V m k → Prop) (X : Sample V M m k) :=
  mask (G X.1) * normalized W X

omit [DecidableEq A] [Nonempty V] [Nonempty A] in
theorem found_eq (W : Rules A M k) (X : Sample V M m k) :
    found W X = (Fintype.card {z // solves W X z}:ℝ) := by
  classical
  exact mask_count _

omit [DecidableEq A] [Nonempty V] [Nonempty A] in
theorem found_nn (W : Rules A M k) (X : Sample V M m k) : 0 ≤ found W X :=
  sum_nonneg fun _ _ => mask_nn _

omit [DecidableEq A] [Nonempty V] [Nonempty A] in
theorem slice_nn (W : Rules A M k) (F) (X : Sample V M m k) : 0 ≤ sliceCount W F X :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mask_nn _) (mask_nn _)) (exp_pos _).le

omit [DecidableEq A] [Nonempty V] [Nonempty A] in
theorem slice_true (W : Rules A M k) (X : Sample V M m k) :
    sliceCount W (fun _ => True) X = normalized W X := by
  simp only [sliceCount,normalized,found,keep trivial,one_mul,Finset.sum_mul]

omit [DecidableEq A] [DecidableEq V] [Nonempty V] [Nonempty A] [Fintype A] [Fintype V] in
theorem fixed_assignment (W : Rules A M k) (x : Table V m k) (z : V → A) :
    (iid W.law m).E (fun s => mask (solves W (x,s) z)) =
      ∏ e, W.good (z ∘ x e) := by
  simp only [solves,mask_all]
  exact iid_product W.law m (fun e s => mask (W.test s (z ∘ x e)))

omit [DecidableEq A] [Nonempty A] [DecidableEq V] in
theorem one_plant (W : Rules A M k) (G : Table V m k → Prop) (z : V → A) :
    (game W V m).E (fun X => mask (G X.1) * mask (solves W X z)) =
    W.phi (empirical z) ^ m * chance (iid (planted W z) m) G := by
  rw [game,Dist.prod_E,chance,planted_iid]
  apply Dist.eq
  intro x
  dsimp only
  rw [Dist.left,fixed_assignment,mul_comm]

omit [DecidableEq A] [Nonempty V] in
theorem scale_exact (A V : Type) [Fintype A] [Fintype V] [DecidableEq V] [Nonempty A] (m) :
    surplus A (Fintype.card V) m =
      (Fintype.card (V → A):ℝ)⁻¹ * Fintype.card A ^ m := by
  rw [surplus,baseline,← neg_mul,neg_sub,sub_mul,exp_sub,div_eq_inv_mul,
    exp_nat_mul,exp_nat_mul,exp_log (by positivity),Fintype.card_fun,Nat.cast_pow]

omit [DecidableEq A] in
theorem slice_moment (W : Rules A M k) (G : Table V m k → Prop) (F : (V → A) → Prop) :
    (game W V m).E (fun X => mask (G X.1) * sliceCount W F X) =
      (uniformLaw (V → A)).E (fun z =>
        mask (F z) * (bias W m z * chance (iid (planted W z) m) G)) := by
  simp only [sliceCount,Finset.mul_sum,Dist.sum]
  apply sum_congr rfl
  intro z _
  have he (X : Sample V M m k) :
      mask (G X.1) * (mask (F z)*mask (solves W X z)*surplus A (Fintype.card V) m) =
      mask (F z)*surplus A (Fintype.card V) m*(mask (G X.1)*mask (solves W X z)) := by ring
  simp_rw [he,Dist.left,one_plant,scale_exact,bias,mul_pow]
  change _ = (Fintype.card (V → A):ℝ)⁻¹ * _
  ring

omit [DecidableEq A] in
theorem slice_full (W : Rules A M k) (m : ℕ) (F : (V → A) → Prop) :
    (game W V m).E (sliceCount W F) =
      (uniformLaw (V → A)).E (fun z => mask (F z)*bias W m z) := by
  have he := slice_moment (V := V) (m := m) W (fun _ => True) F
  simpa only [chance,keep trivial,Dist.const,one_mul,mul_one] using he

end
end UE

