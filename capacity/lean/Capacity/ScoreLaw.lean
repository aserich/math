module

public import Capacity.Scores

/-! The two sum-product rules give the likelihood ratios of the
experiments used by the information inequalities. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Ch
variable {A I : Type} [Fintype I] [DecidableEq I] (x : I → BC)

theorem score_row (y : Data x) (u : B₂) :
    (check x).score (y,u) = BP.row u (fun i ↦ (x i).score (y i)) := by
  classical
  simp only [score]
  rw [BP.row_norm]
  have h : 0 < (Fintype.card (I → B₂):ℝ)⁻¹ := by positivity
  refine Eq.trans ?_ (BP.scale (BP.rawRow u (fun i b ↦ (x i).law b (y i))) h)
  apply congrArg BP.normalize
  funext b
  change ((truth I).bind (fun a ↦ (inputData x a).map fun z ↦ (z,b+par a))) (y,u) = _
  rw [FD.bind_apply,truth,FD.unif_pi,FD.unif_E,div_eq_inv_mul]
  congr 1
  apply Fintype.sum_congr
  intro a
  rw [FD.map_apply]
  by_cases hu : b + par a = u
  · simp [hu,Prod.mk.injEq,inputData,FD.pi_apply]
  simp [hu,Prod.mk.injEq]

theorem observe_row (b : B₂) (f : Weight → ℝ) :
    (check x).observe b f = (truth I).E fun a ↦ (inputData x a).E fun y ↦
      f (BP.row (b+par a) fun i ↦ (x i).score (y i)) := by
  rw [observe,check_E]
  simp only [score_row]

variable [Fintype A] [Nonempty A] (p : FD A) (L : Ch A) (t : A → B₂) (s : I → A → B₂)

theorem score_site (hp : p = FD.unif A) (ht : p.map t = fair) (l : L.Y) (y : Data x) :
    (focus p t (held L s x)).score (l,y) =
      BP.site t s (fun a ↦ L.law a l) (fun i ↦ (x i).score (y i)) := by
  unfold score
  rw [BP.site_norm]
  have h : 0 < (Fintype.card A:ℝ)⁻¹ / (1/2) := by positivity
  refine Eq.trans ?_ (BP.scale (BP.rawSite t s (fun a ↦ L.law a l)
    (fun i b ↦ (x i).law b (y i))) h)
  apply congrArg BP.normalize
  funext b
  change (p.fibre t b).E (fun a ↦ L.law a l * (∏ i,(x i).law (s i a) (y i))) = _
  unfold FD.E BP.rawSite
  rw [Finset.mul_sum]
  apply Fintype.sum_congr
  intro a
  have he : p.map t b * p.fibre t b a = p a * FD.pure (t a) b := p.bayes _ _ _
  rw [ht, FD.pure_apply] at he
  have hu : p a = (Fintype.card A : ℝ)⁻¹ := by rw [hp];rfl
  have hb : fair b = 1/2 := by change (Fintype.card B₂:ℝ)⁻¹ = _;simp [B₂]
  rw [hu,hb] at he
  change p.fibre t b a * (L.law a l * (∏ i,(x i).law (s i a) (y i))) = _
  split <;> rename_i hh
  · rw [ite_eq_left hh,mul_one] at he
    rw [← he]
    ring
  rw [ite_eq_right hh,mul_zero] at he
  rw [show p.fibre t b a = 0 by linarith only [he],zero_mul,mul_zero]

theorem marked_site (hp : p = FD.unif A) (ht : p.map t = fair) (f : Mark → ℝ) :
    (focus p t (held L s x)).marked f =
    p.E fun a ↦ (L.law a).E fun l ↦ (inputData x (fun i ↦ s i a)).E fun y ↦
      f (t a,BP.site t s (fun v ↦ L.law v l) fun i ↦ (x i).score (y i)) := by
  unfold marked observe
  rw [← ht,focus_data]
  apply FD.agree
  intro a
  refine (FD.tensor_E (L.law a) (inputData x (fun i ↦ s i a))
    (fun z ↦ f (t a,(focus p t (held L s x)).score z))).trans ?_
  exact FD.agree _ fun l ↦ FD.agree _ fun y ↦
    congrArg (fun w ↦ f (t a,w)) (score_site x p L t s hp ht l y)

end Ch
end
end Capacity

