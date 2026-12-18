module
public import UE.Classes

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}

def diff (P Q : UE.Dist A) := ∑ a, |P a - Q a|

theorem diff_nn (P Q : UE.Dist A) : 0 ≤ diff P Q := sum_nonneg (fun _ _ => abs_nonneg _)

theorem diff_le (P Q : UE.Dist A) (a) : |P a - Q a| ≤ diff P Q :=
  single_le_sum (f := fun a => |P a - Q a|) (fun _ _ => abs_nonneg _) (mem_univ a)

theorem diff_test (P Q : UE.Dist A) (hf : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) :
    |P.E f - Q.E f| ≤ diff P Q := by
  unfold UE.Dist.E
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (hf a).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf a).2

theorem iid_diff (P Q : UE.Dist A) {f : Config A k → ℝ}
    (hf : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) :
    |(iid P k).E f - (iid Q k).E f| ≤ k * diff P Q := by
  induction k with
  | zero => simp [iid_zero]
  | succ k ih =>
    rw [iid_succ,iid_succ,Nat.cast_succ,add_mul,one_mul]
    refine le_trans (abs_sub_le _ (P.E fun a => (iid Q k).E fun y => f (Fin.cons a y)) _)
      (add_le_add ?_ (diff_test _ _ fun a => (iid Q k).bounds (fun y => hf (Fin.cons a y))))
    rw [← P.sub]
    exact P.abs_bound fun a => ih (f := fun y => f (Fin.cons a y)) fun _ => hf _

theorem iid_at (P : UE.Dist A) (i : Fin k) (f : A → ℝ) :
    (iid P k).E (fun x => f (x i)) = P.E f := by
  rw [iid_refresh P i]
  simp

theorem iid_product (P : UE.Dist A) (k : ℕ) (f : Fin k → A → ℝ) :
    (iid P k).E (fun y => ∏ i, f i (y i)) = ∏ i, P.E (f i) := by
  change (∑ y : Config A k, (∏ i, P (y i)) * ∏ i, f i (y i)) = _
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (v : A) => P v * f i v)]
  rfl

theorem gm_bound (hk : 0 < k) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i, x i ≤ (∑ i, x i ^ k) / k := by
  have hw : (∑ _ : Fin k, ((k:ℝ)⁻¹)) = 1 := by simp [Nat.ne_of_gt hk]
  have hh := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin k => (k:ℝ)⁻¹)
    (fun i => x i ^ k) (fun _ _ => by positivity) hw (fun i _ => pow_nonneg (hx i) _)
  simpa only [Real.pow_rpow_inv_natCast (hx _) hk.ne',← Finset.mul_sum,
    div_eq_inv_mul] using hh

end
end UE

