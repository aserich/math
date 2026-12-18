module
public import UE.Rules

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}

def favor (P : UE.Dist A) (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) : UE.Dist A :=
  if h : 0 < P.E f then
    ⟨fun a => P a*f a / P.E f, fun a => div_nonneg (mul_nonneg (P.nn a) (hf a)) h.le,by
      rw [← Finset.sum_div];exact div_self h.ne'⟩
  else P

theorem favor_at (hf : ∀ a, 0 ≤ f a) (a : A) :
    P.E f * favor P f hf a = P a * f a := by
  unfold favor
  split
  next h => exact mul_div_cancel₀ _ h.ne'
  next h =>
    have hu := single_le_sum (f := fun a => P a * f a)
      (fun a _ => mul_nonneg (P.nn _) (hf _)) (mem_univ a)
    have ht := le_antisymm (le_of_not_gt h) (P.nonneg hf)
    change P a * f a ≤ P.E f at hu
    rw [ht,zero_mul]
    exact le_antisymm (mul_nonneg (P.nn a) (hf a)) (hu.trans_eq ht)

theorem favor_E (hf : ∀ a, 0 ≤ f a) (g : A → ℝ) :
    P.E f * (favor P f hf).E g = P.E fun a => f a * g a := by
  rw [← Dist.left]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,mul_comm _ (P.E f),favor_at,mul_assoc]

theorem favor_iid (hf : ∀ a, 0 ≤ f a) (m : ℕ) (g : Config A m → ℝ) :
    P.E f ^ m * (iid (favor P f hf) m).E g =
      (iid P m).E fun x => (∏ i, f (x i)) * g x := by
  simp only [Dist.E,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  change P.E f ^ m * ((∏ i, favor P f hf (x i))*g x) =
    (∏ i, P (x i)) * ((∏ i, f (x i))*g x)
  rw [← mul_assoc,← mul_assoc,← prod_mul_distrib]
  simp only [← favor_at hf,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

variable [Nonempty V] {z : V → A}

def planted (W : Rules A M k) (z : V → A) :=
  favor (iid (uniformLaw V) k) (fun u => W.good (z ∘ u))
    (fun _ => (W.good_mem _).1)

theorem planted_E (W : Rules A M k) (z : V → A) (g : Row V k → ℝ) :
    W.phi (empirical z) * (planted W z).E g =
      (iid (uniformLaw V) k).E fun u => W.good (z ∘ u) * g u := by
  rw [Rules.phi,empirical,← iid_map,planted,favor_E]

theorem planted_iid (W : Rules A M k) (z : V → A) (g : Table V m k → ℝ) :
    W.phi (empirical z) ^ m * (iid (planted W z) m).E g =
      (iid (iid (uniformLaw V) k) m).E fun x => (∏ i, W.good (z ∘ x i)) * g x := by
  rw [Rules.phi,empirical,← iid_map,planted,favor_iid]

end
end UE

