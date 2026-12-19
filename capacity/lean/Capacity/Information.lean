module

public import Capacity.Entropy

/-! Conditional independence and comparison of experiments.
A refinement composes with a stochastic channel to produce the coarser one. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace FD

variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

def pay (p : FD A) (k : A → FD B) : ℝ :=
  (p.bind k).ent - p.E fun a ↦ (k a).ent

variable (p : FD A) (k : A → FD B) (l : B → FD C)

theorem pay_nonneg : 0 ≤ p.pay k := sub_nonneg.mpr (p.ent_bind_ge k)

theorem pay_post : p.pay k = p.ent - (p.bind k).E (fun b ↦ (p.post k b).ent) := by
  unfold pay
  linarith only [p.chain k]

theorem pay_le : p.pay k ≤ p.ent := by
  rw [pay_post]
  exact sub_le_self _ (nonneg _ fun _ ↦ ent_nonneg _)

theorem post_mean (f : A → ℝ) :
    (p.bind k).E (fun b ↦ (p.post k b).E f) = p.E f := by
  simpa only [const] using (p.disintegrate k (fun a _ ↦ f a)).symm

theorem post_bind (c : C) (h : 0 < (p.bind k).bind l c) :
    p.post (fun a ↦ (k a).bind l) c = ((p.bind k).post l c).bind (p.post k) := by
  apply ext
  intro a
  apply mul_left_cancel₀ h.ne'
  have he := p.bayes (fun a ↦ (k a).bind l) c a
  rw [← bind_assoc] at he
  rw [he,bind_apply,bind_apply ((p.bind k).post l c),E,E,Finset.mul_sum,Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun b ↦ ?_
  rw [← mul_assoc,← mul_assoc, bayes]
  rw [mul_right_comm (p.bind k b),bayes]

theorem pay_process :
    p.pay (fun a ↦ (k a).bind l) ≤ p.pay k := by
  rw [pay_post,pay_post,← bind_assoc]
  apply sub_le_sub_left
  rw [← (p.bind k).post_mean l (fun b ↦ (p.post k b).ent)]
  refine mono_pos _ fun c h ↦ ?_
  rw [post_bind p k l c h]
  exact ent_bind_ge _ _

theorem pay_mix (r : FD I) (q : I → FD A) :
    (r.bind q).pay k = r.pay (fun i ↦ (q i).bind k) + r.E fun i ↦ (q i).pay k := by
  simp only [pay,bind_assoc,bind_E,sub]
  ring

theorem loss_concave (r : FD I) (q : I → FD A) :
    r.E (fun i ↦ (q i).pay k - (q i).pay (fun a ↦ (k a).bind l)) ≤
      (r.bind q).pay k - (r.bind q).pay (fun a ↦ (k a).bind l) := by
  rw [sub,pay_mix,pay_mix (fun a ↦ (k a).bind l)]
  have he := r.pay_process (fun i ↦ (q i).bind k) l
  simp only [bind_assoc] at he
  linarith

theorem pay_relabel (f : B → C) (hf : Function.Injective f) :
    p.pay (fun a ↦ (k a).map f) = p.pay k := by
  have he : p.bind (fun a ↦ (k a).map f) = (p.bind k).map f :=
    ext_E (fun g ↦ by simp)
  simp_rw [pay,he,ent_map_inj _ _ hf]

theorem pay_map {D : Type} [Fintype D] (g : A → D) (f : D → FD B) :
    p.pay (fun a ↦ f (g a)) = (p.map g).pay f := by
  have he : p.bind (fun a ↦ f (g a)) = (p.map g).bind f :=
    ext_E (fun h ↦ by simp)
  rw [pay,pay,he,map_E]

theorem pay_pure (f : A → B) : p.pay (fun a ↦ pure (f a)) = (p.map f).ent := by
  simp [pay,map]

theorem output_tensor (n : A → FD C) :
    p.bind (fun a ↦ (k a).tensor (n a)) =
      (p.bind k).join (fun b ↦ (p.post k b).bind n) := by
  ext ⟨b,c⟩
  rw [bind_apply,join_apply,bind_apply (p.post k b),E,E,Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun a ↦ by rw [← mul_assoc,bayes,tensor_apply,mul_assoc]

theorem pay_tensor (n : A → FD C) :
    p.pay (fun a ↦ (k a).tensor (n a)) =
      p.pay k + (p.bind k).E (fun b ↦ (p.post k b).pay n) := by
  simp only [pay,output_tensor,ent_join,ent_tensor,add,sub,post_mean]
  ring

theorem pay_second (n : A → FD C) (l : C → FD I) :
    p.pay (fun a ↦ (k a).tensor ((n a).bind l)) ≤
      p.pay (fun a ↦ (k a).tensor (n a)) := by
  rw [pay_tensor,pay_tensor]
  exact add_le_add_right ((p.bind k).mono (fun b ↦ pay_process _ _ _)) _

theorem payoff_decreases (n : A → FD I) {D : Type} [Fintype D] (m : I → FD D) :
    (p.bind k).E (fun b ↦ (p.post k b).pay n - (p.post k b).pay (fun a ↦ (n a).bind m)) ≤
      (p.bind (fun a ↦ (k a).bind l)).E (fun c ↦
        (p.post (fun a ↦ (k a).bind l) c).pay n -
        (p.post (fun a ↦ (k a).bind l) c).pay (fun a ↦ (n a).bind m)) := by
  rw [← (p.bind k).post_mean l, ← bind_assoc]
  refine mono_pos _ fun c h ↦ ?_
  rw [post_bind p k l c h]
  exact loss_concave n m _ _

theorem pay_mixture {U : I → Type} [∀ i,Fintype (U i)] (r : FD I)
    (n : ∀ i,A → FD (U i)) :
    p.pay (fun a ↦ r.mix (fun i ↦ n i a)) = r.E (fun i ↦ p.pay (n i)) := by
  have he : p.bind (fun a ↦ r.mix (fun i ↦ n i a)) =
      r.mix (fun i ↦ p.bind (n i)) := by
    apply ext_E
    intro f
    simp only [bind_E,mix_E]
    exact swap p r (fun a i ↦ (n i a).E fun x ↦ f ⟨i,x⟩)
  simp only [pay,he,ent_mix,add,const,sub]
  rw [p.swap r (fun a i ↦ (n i a).ent)]
  ring

end FD
end
end Capacity

