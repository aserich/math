module

public import Capacity.Channel

/-! Information supplied by a single coordinate of a vector experiment. -/

@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace FD

variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C]
variable (p : FD A) (s : A → B)

def fibre (b : B) : FD A := p.post (fun a ↦ pure (s a)) b

theorem fibre_E (f : A → ℝ) :
    (p.map s).E (fun b ↦ (p.fibre s b).E f) = p.E f := p.post_mean _ f

theorem fibre_joint (f : A → B → ℝ) :
    (p.map s).E (fun b ↦ (p.fibre s b).E fun a ↦ f a b) = p.E (fun a ↦ f a (s a)) := by
  simpa only [pure_E] using! (p.disintegrate (fun a ↦ pure (s a)) f).symm

theorem fibre_pos {b : B} (hb : 0 < p.map s b) {a : A} (ha : 0 < p.fibre s b a) :
    s a = b := by
  classical
  by_contra hn
  have he := p.bayes (fun a ↦ pure (s a)) b a
  rw [pure_apply,ite_eq_right hn,mul_zero] at he
  exact (mul_pos hb ha).ne' he

theorem fibre_map (f : A → B) (hf : Function.Injective f) {a : A} (ha : 0 < p a) :
    p.fibre f (f a) = pure a := by
  classical
  apply ext_E
  intro g
  rw [pure_E]
  exact ((p.fibre f (f a)).agree_pos (g:=fun _ ↦ g a)
    (fun x hx ↦ congrArg g (hf (p.fibre_pos f (p.map_pos f a ha) hx)))).trans (const _ _)

theorem pay_constant (q : FD B) : p.pay (fun _ ↦ q) = 0 := by
  simp [pay,bind_const]

end FD

namespace Ch
variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C]
variable (p : FD A) (s : A → B) (x : Ch A)

abbrev focus : Ch B := ⟨x.Y,fun b ↦ (p.fibre s b).bind x.law⟩

theorem focus_law (b : B) : (focus p s x).law b = (p.fibre s b).bind x.law := rfl

theorem focus_data (f : B → x.Y → ℝ) :
    (p.map s).E (fun b ↦ ((focus p s x).law b).E (f b)) =
      p.E fun a ↦ (x.law a).E (f (s a)) := by
  simp only [FD.bind_E]
  exact p.fibre_joint s (fun a b ↦ (x.law a).E (f b))

theorem focus_output :
    (p.map s).bind (focus p s x).law = p.bind x.law := by
  apply FD.ext_E
  intro f
  rw [FD.bind_E,FD.bind_E]
  exact focus_data p s x (fun _ ↦ f)

theorem focus_posterior (y : x.Y) (hy : 0 < p.bind x.law y) :
    (p.map s).post (focus p s x).law y = (p.post x.law y).map s := by
  classical
  ext b
  apply mul_left_cancel₀ hy.ne'
  have he := (p.map s).bayes (focus p s x).law y b
  rw [focus_output] at he
  rw [he,focus_law,FD.bind_apply,FD.E,Finset.mul_sum,FD.map_apply (p.post x.law y),Finset.mul_sum]
  apply Fintype.sum_congr
  intro a
  rw [← mul_assoc, show p.map s b*p.fibre s b a = p a * FD.pure (s a) b
    from p.bayes _ _ _,FD.pure_apply]
  split <;> simp [FD.bayes]

theorem focus_mono {x x' : Ch A} (h : x ≤ x') : focus p s x ≤ focus p s x' := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun b ↦ by
    change (p.fibre s b).bind x.law = ((p.fibre s b).bind x'.law).bind k
    rw [funext hk,FD.bind_assoc]⟩

theorem gain_focus (e : Ch B) :
    (pull s e).gain p x = e.gain (p.map s) (focus p s x) := by
  rw [gain_post,gain_post,focus_output]
  apply FD.agree_pos
  intro y hy
  rw [focus_posterior p s x y hy]
  exact FD.pay_map _ s e.law

theorem focus_pair (e : Ch B) (hs : ∀ b, 0 < p.map s b) :
    focus p s (x.pair (pull s e)) = (focus p s x).pair e := by
  have he : (fun b ↦ (p.fibre s b).bind (fun a ↦ (x.law a).tensor (e.law (s a)))) =
       fun b ↦ ((p.fibre s b).bind x.law).tensor (e.law b) := by
    funext b
    apply FD.ext_E
    intro f
    simp only [FD.bind_E,FD.tensor_E]
    exact FD.agree_pos _ fun a ha ↦ by rw [p.fibre_pos s (hs b) ha]
  exact congrArg (fun k : B → FD (x.Y × e.Y) ↦ Ch.mk (x.Y × e.Y) k) he

theorem gain_see :
    (see s).gain p x = (focus p s x).residual (p.map s) := by
  rw [gain_post,residual_post,focus_output]
  apply FD.agree_pos
  intro y hy
  rw [focus_posterior p s x y hy,info_see]

theorem focus_see (hs : ∀ b, 0 < p.map s b) : full B ≤ focus p s (see s) := by
  apply proj (x:=full B) (y:=focus p s (see s)) id
  intro b f
  change B → ℝ at f
  change (FD.pure b).E f = ((p.fibre s b).bind (fun a ↦ FD.pure (s a))).E f
  simp only [FD.pure_E,FD.bind_E]
  rw [← (p.fibre s b).const (f b)]
  exact FD.agree_pos _ (fun a ha ↦ congrArg f (p.fibre_pos s (hs b) ha).symm)

theorem gain_all_full (x : Ch A) : (full A).gain p x = x.residual p := by
  unfold gain residual
  rw [le_antisymm (info_le p _) (by
    rw [← info_full p]; exact info_mono p (right _ _))]

end Ch
end
end Capacity

