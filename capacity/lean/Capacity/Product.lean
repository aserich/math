module

public import Capacity.Probability

/-! Independent finite products and randomization with a reported index. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section
namespace FD

variable {I : Type} [Fintype I] {A B C : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]

def mix (p : FD I) (q : ∀ i, FD (A i)) : FD (Sigma A) where
  mass x := p x.1 * q x.1 x.2
  nn x := mul_nonneg (p.nn x.1) ((q x.1).nn x.2)
  total := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ p.total
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    change (∑ a, p i * q i a) = p i
    rw [← Finset.mul_sum, (q i).total,mul_one]

theorem mix_apply (p : FD I) (q : ∀ i, FD (A i)) (i : I) (a : A i) :
    p.mix q ⟨i,a⟩ = p i * q i a := rfl

@[simp] theorem mix_E (p : FD I) (q : ∀ i, FD (A i)) (f : Sigma A → ℝ) :
    (p.mix q).E f = p.E fun i ↦ (q i).E fun a ↦ f ⟨i,a⟩ := by
  simp only [E,mix,Fintype.sum_sigma,Finset.mul_sum,mul_assoc]

variable [DecidableEq I]
def pi (p : ∀ i, FD (A i)) : FD (∀ i, A i) where
  mass a := ∏ i, p i (a i)
  nn _ := prod_nonneg (fun i _ ↦ (p i).nn _)
  total := by rw [← Fintype.prod_sum (fun i a ↦ p i a)]; simp

variable (p : ∀ i, FD (A i))

theorem pi_apply (a : ∀ i, A i) : pi p a = ∏ i, p i (a i) := rfl

theorem pi_E_prod (f : ∀ i, A i → ℝ) :
    (pi p).E (fun x ↦ ∏ i, f i (x i)) = ∏ i, (p i).E (f i) := by
  unfold E
  rw [Fintype.prod_sum (fun i a ↦ p i a * f i a)]
  simp only [pi_apply,prod_mul_distrib]

theorem unif_pi [∀ i, Nonempty (A i)] :
    pi (fun i ↦ unif (A i)) = unif (∀ i, A i) := by
  ext a
  change (∏ i, (Fintype.card (A i):ℝ)⁻¹) = (Fintype.card (∀ i,A i) : ℝ)⁻¹
  rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]

theorem ext_prod {p q : FD (∀ i, A i)} (h : ∀ f : ∀ i, A i → ℝ,
    p.E (fun x ↦ ∏ i, f i (x i)) = q.E (fun x ↦ ∏ i, f i (x i))) : p = q := by
  classical
  ext a
  have he (x : ∀ i, A i) : (∏ i, if x i = a i then (1:ℝ) else 0) =
      if x = a then 1 else 0 := by
    by_cases hx : x = a
    · simp [hx]
    rw [ite_eq_right hx]
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext hx)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have ht := h (fun i b ↦ if b = a i then (1:ℝ) else 0)
  simp_rw [he] at ht
  rwa [single,single] at ht

theorem pi_map (f : ∀ i, A i → B i) :
    (pi p).map (fun x i ↦ f i (x i)) = pi (fun i ↦ (p i).map (f i)) := by
  apply ext_prod
  intro g
  simp only [map_E,pi_E_prod]
  exact pi_E_prod p (fun i a ↦ g i (f i a))

theorem pi_bind (k : ∀ i, A i → FD (B i)) :
    (pi p).bind (fun a ↦ pi fun i ↦ k i (a i)) = pi (fun i ↦ (p i).bind (k i)) := by
  ext b
  simp only [bind_apply,pi_apply]
  exact pi_E_prod p (fun i a ↦ k i a (b i))

theorem pi_join (k : ∀ i, A i → FD (B i)) :
    (pi p).join (fun a ↦ pi fun i ↦ k i (a i)) =
      (pi fun i ↦ (p i).join (k i)).map (fun w ↦ (fun i ↦ (w i).1,fun i ↦ (w i).2)) := by
  let e : (∀ i, A i × B i) ≃ (∀ i, A i) × (∀ i, B i) :=
    ⟨fun w ↦ (fun i ↦ (w i).1,fun i ↦ (w i).2),fun v i ↦ (v.1 i,v.2 i),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  ext v
  obtain ⟨w,rfl⟩ := e.surjective v
  change _ = (pi fun i ↦ (p i).join (k i)).map e (e w)
  rw [map_apply_inj _ e e.injective]
  change ((∏ i, p i (w i).1)*(∏ i, k i (w i).1 (w i).2)) =
    ∏ i, p i (w i).1*k i (w i).1 (w i).2
  rw [prod_mul_distrib]

theorem pi_split (i : I) :
    (pi p).map (Equiv.piSplitAt i A) =
      (p i).tensor (pi fun j : {j // j ≠ i} ↦ p j) := by
  ext v
  obtain ⟨a,rfl⟩ := (Equiv.piSplitAt i A).surjective v
  rw [map_apply_inj _ _ (Equiv.piSplitAt i A).injective,Equiv.piSplitAt_apply,
    tensor_apply,pi_apply,pi_apply]
  rw [← Finset.prod_subtype (univ.erase i)
    (show ∀ x, x ∈ univ.erase i ↔ x ≠ i from by simp) (fun j ↦ p j (a j))]
  exact (mul_prod_erase _ _ (mem_univ i)).symm

theorem pi_split_E (i : I) (f : (∀ i, A i) → ℝ) :
    (pi p).E f = (p i).E (fun a ↦
      (pi fun j : {j // j ≠ i} ↦ p j).E fun b ↦ f ((Equiv.piSplitAt i A).symm (a,b))) := by
  have h := congrArg (fun r ↦ r.E (fun x ↦ f ((Equiv.piSplitAt i A).symm x)))
    (pi_split p i)
  simpa only [map_E,Equiv.symm_apply_apply,tensor_E] using h

@[simp] theorem pi_marginal (i : I) :
    (pi p).map (fun x ↦ x i) = p i := by
  apply ext_E
  intro f
  have h := congrArg (fun r ↦ r.E (fun x ↦ f x.1)) (pi_split p i)
  simpa only [map_E,Equiv.piSplitAt_apply,tensor_E,const] using h

@[simp] theorem pi_E_coord (i : I) (f : A i → ℝ) :
    (pi p).E (fun x ↦ f (x i)) = (p i).E f := by
  rw [← map_E (pi p) (fun x ↦ x i),pi_marginal]

theorem pi_split_set (s : I → Prop) [DecidablePred s] :
    (pi p).map (Equiv.piEquivPiSubtypeProd s A) =
      (pi fun j : {j // s j} ↦ p j).tensor (pi fun j : {j // ¬s j} ↦ p j) := by
  let e := Equiv.piEquivPiSubtypeProd s A
  ext x
  obtain ⟨a,rfl⟩ := e.surjective x
  rw [map_apply_inj _ e e.injective, pi_apply]
  exact (Fintype.prod_subtype_mul_prod_subtype s (fun j ↦ p j (a j))).symm

theorem pi_restrict (s : I → Prop) [DecidablePred s] :
    (pi p).map (fun x (j : {j // s j}) ↦ x j) = pi (fun j : {j // s j} ↦ p j) := by
  apply ext_E
  intro f
  have h := congrArg (fun r ↦ r.E (fun x ↦ f x.1)) (pi_split_set p s)
  simpa only [map_E,tensor_E,const] using! h

theorem pi_single (i : I) (q : ∀ i, FD (A i)) (h : ∀ j, j ≠ i → p j = q j) :
    (pi p).map (fun x (j : {j // j ≠ i}) ↦ x j) =
      (pi q).map (fun x (j : {j // j ≠ i}) ↦ x j) := by
  rw [pi_restrict, pi_restrict]
  exact congrArg pi (funext fun j ↦ h j j.property)

theorem pi_relabel {J : Type} [Fintype J] [DecidableEq J] (e : J ≃ I) :
    (pi p).map (fun x j ↦ x (e j)) = pi (fun j ↦ p (e j)) := by
  let v : (∀ i,A i) ≃ (∀ j, A (e j)) := Equiv.piCongrLeft' A e.symm
  ext x
  obtain ⟨y,rfl⟩ := v.surjective x
  change (pi p).map v (v y) = _
  rw [map_apply_inj _ _ v.injective, pi_apply, pi_apply]
  exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm

end FD
end
end Capacity

