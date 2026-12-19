module

public import Capacity.Product
public import Capacity.Series
public import Mathlib.Algebra.BigOperators.Field

/-! Base-two entropy, the chain rule, and data processing for finite channels. -/

@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

def lb (x : ℝ) : ℝ := Real.log x / Real.log 2

@[simp] theorem lb_one : lb 1 = 0 := by simp [lb]
@[simp] theorem lb_two : lb 2 = 1 := div_self log2pos.ne'

theorem lb_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    lb (a*b) = lb a + lb b := by rw [lb, log_mul ha hb,add_div]; rfl

theorem lb_inv (a : ℝ) : lb a⁻¹ = -lb a := by rw [lb,log_inv,neg_div]; rfl

theorem lb_pow (a : ℝ) (m : ℕ) : lb (a^m) = m * lb a := by
  rw [lb, log_pow, mul_div_assoc]
  rfl

namespace FD

variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C]
variable (p : FD A) (q : FD B)

def ent : ℝ := -p.E (fun a ↦ lb (p a))

theorem ent_nonneg : 0 ≤ p.ent := by
  rw [ent,neg_nonneg]
  exact p.le fun a ↦ div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (p.nn a) (p.le_one a)) log2pos.le

theorem ent_gibbs (r : FD A) (hr : ∀ a, 0 < p a → 0 < r a) :
    p.ent ≤ -p.E (fun a ↦ lb (r a)) := by
  have he (a : A) : p a * Real.log (r a) - p a * Real.log (p a) ≤ r a - p a := by
    rcases (p.nn a).eq_or_lt with h|h
    · simpa only [← h,zero_mul,sub_zero] using r.nn a
    have hu := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hr a h) h)) h.le
    rw [Real.log_div (hr a h).ne' h.ne',mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at hu
    simpa only [mul_one] using hu
  rw [ent,neg_le_neg_iff, E,E]
  simp only [lb,← mul_div_assoc,← sum_div]
  refine div_le_div_of_nonneg_right ?_ log2pos.le
  have hh := sum_le_sum (s:=univ) (fun a _ ↦ he a)
  rwa [sum_sub_distrib,sum_sub_distrib,one,one,sub_self,sub_nonpos] at hh

theorem ent_unif [Nonempty A] : (unif A).ent = lb (Fintype.card A) := by
  rw [ent]
  change -(unif A).E (fun _ ↦ lb (Fintype.card A : ℝ)⁻¹) = _
  rw [const,lb_inv,neg_neg]

theorem ent_fair : (unif B₂).ent = 1 := by
  rw [ent_unif]; norm_num [B₂]

theorem ent_le : p.ent ≤ lb (Fintype.card A) := by
  let : Nonempty A := ⟨p.exists_pos.choose⟩
  have h := p.ent_gibbs (unif A) (fun a _ ↦ unif_pos a)
  change p.ent ≤ -(p.E (fun _ ↦ lb (Fintype.card A : ℝ)⁻¹)) at h
  rwa [const,lb_inv,neg_neg] at h

@[simp] theorem ent_pure (a : A) : (pure a).ent = 0 := by
  classical
  simp [ent]

theorem ent_map_inj (f : A → B) (hf : Function.Injective f) :
    (p.map f).ent = p.ent := by
  rw [ent,map_E,ent]
  simp_rw [map_apply_inj p _ hf]

theorem ent_join (k : A → FD B) :
    (p.join k).ent = p.ent + p.E (fun a ↦ (k a).ent) := by
  have he : (p.join k).E (fun v ↦ lb (p.join k v)) =
      (p.join k).E (fun v ↦ lb (p v.1) + lb (k v.1 v.2)) := by
    refine agree_pos _ ?_
    rintro ⟨a,b⟩ h
    rw [join_apply] at h ⊢
    exact lb_mul (left_ne_zero_of_mul h.ne') (right_ne_zero_of_mul h.ne')
  have hn (r : A → ℝ) : p.E (fun a ↦ -r a) = -p.E r := by
    simp [E]
  simp only [ent,he,add,join_E,const,hn,neg_add]

theorem ent_tensor : (p.tensor q).ent = p.ent + q.ent := by
  simp [tensor,ent_join]

variable [Fintype I] {U : I → Type} [∀ i,Fintype (U i)]
theorem ent_mix (r : FD I) (s : ∀ i,FD (U i)) :
    (r.mix s).ent = r.ent + r.E (fun i ↦ (s i).ent) := by
  have he : (r.mix s).E (fun v ↦ lb (r.mix s v)) =
      (r.mix s).E (fun v ↦ lb (r v.1) + lb (s v.1 v.2)) := by
    refine agree_pos _ ?_
    rintro ⟨i,a⟩ h
    rw [mix_apply] at h ⊢
    exact lb_mul (left_ne_zero_of_mul h.ne') (right_ne_zero_of_mul h.ne')
  have hn (f : I → ℝ) : r.E (fun i ↦ -f i) = -r.E f := by simp [E]
  simp only [ent,he,add,mix_E,const,hn,neg_add]

theorem ent_pi [DecidableEq I] (r : ∀ i,FD (U i)) :
    (pi r).ent = ∑ i, (r i).ent := by
  have he : (pi r).E (fun v ↦ lb (pi r v)) =
      (pi r).E (fun v ↦ ∑ i, lb (r i (v i))) := by
    refine agree_pos _ fun v h ↦ ?_
    rw [pi_apply] at h ⊢
    simp only [lb,Real.log_prod (Finset.prod_ne_zero_iff.mp h.ne'),sum_div]
  rw [ent,he,sum]
  simp only [ent,sum_neg_distrib]
  congr 1
  exact Fintype.sum_congr _ _ fun i ↦ pi_E_coord r i (fun a ↦ lb (r i a))

theorem bind_pos (k : A → FD B) (a : A) (b : B) (ha : 0 < p a) (hb : 0 < k a b) :
    0 < p.bind k b := by
  rw [bind_apply,E]
  exact sum_pos' (fun x _ ↦ mul_nonneg (p.nn x) ((k x).nn b)) ⟨a,mem_univ _,mul_pos ha hb⟩

/-- Concavity with arbitrary finite mixtures. -/
theorem ent_bind_ge (k : A → FD B) :
    p.E (fun a ↦ (k a).ent) ≤ (p.bind k).ent := by
  have h := p.mono_pos (f:=fun a ↦ (k a).ent)
    (g:=fun a ↦ -(k a).E (fun b ↦ lb (p.bind k b)))
    fun a ha ↦ (k a).ent_gibbs _ (fun b hb ↦ p.bind_pos k a b ha hb)
  refine h.trans_eq ?_
  rw [ent,bind_E]
  simp [E]

def post (k : A → FD B) (b : B) : FD A :=
  if h : 0 < p.bind k b then
    ⟨fun a ↦ p a * k a b / p.bind k b,
     fun a ↦ div_nonneg (mul_nonneg (p.nn a) ((k a).nn b)) h.le,
     by rw [← sum_div]; exact div_self h.ne'⟩
  else p

theorem post_apply (k : A → FD B) (b : B) (h : 0 < p.bind k b) (a : A) :
    p.post k b a = p a*k a b / p.bind k b := by
  rw [post,dite_eq_left h]

theorem bayes (k : A → FD B) (b : B) (a : A) :
    p.bind k b * p.post k b a = p a * k a b := by
  rcases ((p.bind k).nn b).eq_or_lt with h|h
  · have hb : p a*k a b ≤ p.bind k b :=
      single_le_sum (f:=fun x ↦ p x * k x b)
        (fun i _ ↦ mul_nonneg (p.nn i) ((k i).nn b)) (mem_univ a)
    rw [← h,zero_mul]
    exact le_antisymm (mul_nonneg (p.nn a) ((k a).nn b)) (hb.trans_eq h.symm)
  rw [post_apply _ _ _ h, mul_div_cancel₀ _ h.ne']

theorem flip_join (k : A → FD B) :
    (p.join k).map Prod.swap = (p.bind k).join (p.post k) := by
  ext ⟨b,a⟩
  rw [join_apply,bayes]
  exact (p.join k).map_apply_inj _ (Equiv.prodComm _ _).injective (a,b)

theorem disintegrate (k : A → FD B) (f : A → B → ℝ) :
    p.E (fun a ↦ (k a).E (f a)) =
    (p.bind k).E (fun b ↦ (p.post k b).E fun a ↦ f a b) := by
  have h := congrArg (fun r ↦ r.E (fun x ↦ f x.2 x.1)) (p.flip_join k)
  simpa only [map_E,join_E] using! h

theorem chain (k : A → FD B) :
    p.ent + p.E (fun a ↦ (k a).ent) =
      (p.bind k).ent + (p.bind k).E (fun b ↦ (p.post k b).ent) := by
  rw [← ent_join,← ent_join,← flip_join]
  exact ((p.join k).ent_map_inj _ (Equiv.prodComm _ _).injective).symm

end FD
end
end Capacity

