module
public import UE.Plant

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}

omit [Fintype A] [Fintype V] [DecidableEq A] [Nonempty V] in
theorem tuple_mask (u : Row V k) (v : Row A k) (z : V → A) (f : V → ℝ) :
    mask (z ∘ u = v) * (∏ i, f (u i)) =
      ∏ i, mask (z (u i) = v i) * f (u i) := by
  simp only [funext_iff,Function.comp_apply,mask_all,prod_mul_distrib]

theorem class_product (h : ∀ a, 0 < empirical z a) (g : Row A k → ℝ) (f : V → ℝ) :
    (iid (uniformLaw V) k).E (fun u => g (z ∘ u) * ∏ i, f (u i)) =
    (iid (empirical z) k).E (fun v => g v * ∏ i, (members z (v i) (h _)).E f) := by
  have he (u : Row V k) : g (z ∘ u) * ∏ i, f (u i) =
      ∑ v : Row A k, g v * ∏ i, mask (z (u i) = v i) * f (u i) := by
    simp_rw [← tuple_mask]
    simp [mask_def,ite_mul,mul_ite]
  simp_rw [he]
  rw [Dist.sum (iid (uniformLaw V) k) univ (fun u v => g v * ∏ i, mask (z (u i) = v i) * f (u i))]
  apply sum_congr rfl
  intro v _
  rw [Dist.left,iid_product _ _ (fun i a => mask (z a = v i)*f a)]
  simp_rw [members_disintegrate (h _),prod_mul_distrib]
  exact mul_left_comm ..

variable [DecidableEq V]

theorem planted_inside (W : Rules A M k) (h : ∀ a, 0 < empirical z a) (S : Finset V) :
    W.phi (empirical z) * (planted W z).E (fun u => inside u S) =
      (iid (empirical z) k).E fun v =>
        W.good v * ∏ i, rateIn (members z (v i) (h _)) S := by
  rw [planted_E]
  simp_rw [inside_product]
  exact class_product h _ (fun v => token v S)

end
end UE

