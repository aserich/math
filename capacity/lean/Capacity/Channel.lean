module

public import Capacity.Information

/-! Finite experiments, Blackwell comparison, and the two incidence inequalities. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

structure Ch (A : Type) where
  Y : Type
  [out : Fintype Y]
  law : A → FD Y

attribute [instance] Ch.out

namespace Ch
variable {A B I : Type} {x x' y y' : Ch A}
def weaker (x y : Ch A) : Prop :=
  ∃ k : y.Y → FD x.Y, ∀ a, x.law a = (y.law a).bind k

instance : Preorder (Ch A) where
  le := weaker
  le_refl x := ⟨FD.pure,fun _ ↦ (FD.bind_pure _).symm⟩
  le_trans x y z := by
    rintro ⟨k,h⟩ ⟨l,g⟩
    exact ⟨fun a ↦ (l a).bind k,fun a ↦ by rw [h,g,FD.bind_assoc]⟩

theorem refines {x y : Ch A} (k : y.Y → FD x.Y)
    (h : ∀ a f, (x.law a).E f = (y.law a).E (fun b ↦ (k b).E f)) : x ≤ y :=
  ⟨k,fun a ↦ FD.ext_E fun f ↦ by rw [h,FD.bind_E]⟩

theorem proj {x y : Ch A} (k : y.Y → x.Y)
    (h : ∀ a f, (x.law a).E f = (y.law a).E (fun b ↦ f (k b))) : x ≤ y :=
  refines (fun y ↦ FD.pure (k y)) fun a f ↦ by simp only [FD.pure_E]; exact h a f

def null (A : Type) : Ch A := ⟨Unit,fun _ ↦ FD.pure ()⟩
def see [Fintype B] (f : A → B) : Ch A := ⟨B,fun a ↦ FD.pure (f a)⟩
def full (A : Type) [Fintype A] : Ch A := see (id : A → A)
def pull (f : B → A) (x : Ch A) : Ch B := ⟨x.Y,fun b ↦ x.law (f b)⟩
def pair (x y : Ch A) : Ch A := ⟨x.Y × y.Y,fun a ↦ (x.law a).tensor (y.law a)⟩
def mix [Fintype I] (p : FD I) (f : I → Ch A) : Ch A :=
  ⟨Σ i,(f i).Y,fun a ↦ p.mix (fun i ↦ (f i).law a)⟩
def all [Fintype I] [DecidableEq I] (f : I → Ch A) : Ch A :=
  ⟨(i : I) → (f i).Y,fun a ↦ FD.pi (fun i ↦ (f i).law a)⟩

theorem null_le (x : Ch A) : null A ≤ x := by
  apply proj (fun _ ↦ ())
  intro a f
  rw [FD.const]
  exact FD.pure_E () f

theorem le_full [Fintype A] (x : Ch A) : x ≤ full A := by
  exact ⟨x.law,fun a ↦ (FD.pure_bind a x.law).symm⟩

theorem pull_mono (f : B → A) (h : x ≤ y) : pull f x ≤ pull f y := by
  obtain ⟨r,h⟩ := h
  exact ⟨r,fun b ↦ h (f b)⟩

@[simp] theorem pair_E (x y : Ch A) (a : A) (f : (x.pair y).Y → ℝ) :
    ((x.pair y).law a).E f = (x.law a).E (fun b ↦ (y.law a).E fun c ↦ f (b,c)) :=
  FD.tensor_E _ _ _

theorem left (x y : Ch A) : x ≤ x.pair y := by
  apply proj Prod.fst
  intro a f
  simp

theorem right (x y : Ch A) : y ≤ x.pair y := by
  apply proj Prod.snd
  intro a f
  simp

theorem pair_mono (h : x ≤ x') (g : y ≤ y') : x.pair y ≤ x'.pair y' := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr⟩ := g
  apply refines (x:=x.pair y) (y:=x'.pair y') (fun z ↦ (l z.1).tensor (r z.2))
  intro a f
  simp only [pair_E,hl,hr,FD.bind_E]
  apply FD.agree
  intro b
  rw [FD.swap (l b) (y'.law a)]
  exact FD.agree _ fun d ↦ (FD.tensor_E (l b) (r d) f).symm

theorem mix_mono [Fintype I] (r : FD I) {u v : I → Ch A} (h : ∀ i,u i ≤ v i) :
    mix r u ≤ mix r v := by
  have ht : ∀ i, ∃ k : (v i).Y → FD (u i).Y,
      ∀ a,(u i).law a = ((v i).law a).bind k := h
  choose k hk using ht
  apply refines (x:=mix r u) (y:=mix r v) (fun z ↦ (k z.1 z.2).map (fun b ↦ (⟨z.1,b⟩ : Σ i,(u i).Y)))
  intro a f
  change (Σ i,(u i).Y) → ℝ at f
  change (r.mix (fun i ↦ (u i).law a)).E f = (r.mix (fun i ↦ (v i).law a)).E
    (fun z : Σ i,(v i).Y ↦ ((k z.1 z.2).map (fun b ↦ (⟨z.1,b⟩ : Σ i,(u i).Y))).E f)
  rw [FD.mix_E,FD.mix_E]
  apply FD.agree
  intro i
  simp only [hk,FD.bind_E,FD.map_E]

theorem all_mono [Fintype I] [DecidableEq I] {u v : I → Ch A} (h : ∀ i,u i ≤ v i) :
    all u ≤ all v := by
  have ht : ∀ i, ∃ k : (v i).Y → FD (u i).Y,
      ∀ a,(u i).law a = ((v i).law a).bind k := h
  choose k hk using ht
  refine ⟨fun z ↦ FD.pi fun i ↦ k i (z i), fun a ↦ ?_⟩
  exact (congrArg FD.pi (funext fun i ↦ hk i a)).trans
    (FD.pi_bind (fun i ↦ (v i).law a) k).symm

variable [Fintype A] (p : FD A)

def info (x : Ch A) := p.pay x.law
def residual (x : Ch A) := p.ent - x.info p
def gain (y x : Ch A) := (x.pair y).info p - x.info p

theorem info_nonneg (x : Ch A) : 0 ≤ x.info p := p.pay_nonneg _
theorem info_le (x : Ch A) : x.info p ≤ p.ent := p.pay_le _
theorem residual_nonneg (x : Ch A) : 0 ≤ x.residual p := sub_nonneg.mpr (x.info_le p)
theorem residual_le (x : Ch A) : x.residual p ≤ p.ent := sub_le_self _ (x.info_nonneg p)

theorem info_mono (h : x ≤ y) : x.info p ≤ y.info p := by
  obtain ⟨l,hl⟩ := h
  rw [info,funext hl]
  exact FD.pay_process _ _ _

theorem residual_anti (h : x ≤ y) : y.residual p ≤ x.residual p :=
  sub_le_sub_left (info_mono p h) _

theorem residual_post (x : Ch A) :
    x.residual p = (p.bind x.law).E fun b ↦ (p.post x.law b).ent := by
  rw [residual,info,FD.pay_post,sub_sub_cancel]

@[simp] theorem info_null : (null A).info p = 0 := by
  change p.pay (fun _ ↦ FD.pure ()) = 0
  simp [FD.pay,FD.bind_const]

@[simp] theorem residual_null : (null A).residual p = p.ent := by simp [residual]

theorem info_see [Fintype B] (f : A → B) : (see f).info p = (p.map f).ent := p.pay_pure f

@[simp] theorem info_full : (full A).info p = p.ent := by rw [full,info_see,FD.map_id]

@[simp] theorem residual_full : (full A).residual p = 0 := by simp [residual]

theorem info_swap (x y : Ch A) : (x.pair y).info p = (y.pair x).info p := by
  unfold info
  change p.pay (fun a ↦ (x.law a).tensor (y.law a)) =
    p.pay (fun a ↦ (y.law a).tensor (x.law a))
  have h := p.pay_relabel (fun a ↦ (x.law a).tensor (y.law a))
    Prod.swap (Equiv.prodComm _ _).injective
  simp_rw [FD.tensor_swap] at h
  exact h.symm

theorem gain_post (y x : Ch A) :
    y.gain p x = (p.bind x.law).E (fun b ↦ y.info (p.post x.law b)) := by
  change p.pay (fun a ↦ (x.law a).tensor (y.law a)) - p.pay x.law = _
  rw [FD.pay_tensor,add_sub_cancel_left]
  rfl

theorem gain_mono (h : y ≤ y') (x : Ch A) : y.gain p x ≤ y'.gain p x :=
  sub_le_sub_right (info_mono p (pair_mono (le_refl x) h)) _

theorem gain_nonneg (y x : Ch A) : 0 ≤ y.gain p x :=
  sub_nonneg.mpr (info_mono p (left x y))

@[simp] theorem null_gain (x : Ch A) : (null A).gain p x = 0 := by
  rw [gain_post];simp

@[simp] theorem gain_null (x : Ch A) : x.gain p (null A) = x.info p := by
  rw [gain,info_swap,info_null,sub_zero]
  exact sub_eq_zero.mp (null_gain p x)

theorem mixed (h : y ≤ y') (g : x ≤ x') :
    y'.gain p x' - y.gain p x' ≤ y'.gain p x - y.gain p x := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨l,hl⟩ := g
  simp only [gain_post,info,funext hm,funext hl,← FD.sub]
  exact p.payoff_decreases x'.law l y'.law m

theorem gain_anti (g : x ≤ x') (y : Ch A) : y.gain p x' ≤ y.gain p x := by
  simpa only [null_gain,sub_zero] using mixed p (null_le y) g

theorem gain_drop (g : x ≤ x') (y : Ch A) :
    y.gain p x - y.gain p x' ≤ x.residual p - x'.residual p := by
  unfold gain residual
  linarith only [info_mono p (pair_mono g (le_refl y))]

theorem gain_upper (h : y ≤ y') (x : Ch A) :
    y'.gain p x - y.gain p x ≤ y'.info p - y.info p := by
  simpa only [gain_null] using mixed p h (null_le x)

theorem info_mix [Fintype I] (r : FD I) (f : I → Ch A) :
    (mix r f).info p = r.E fun i ↦ (f i).info p := p.pay_mixture r (fun i ↦ (f i).law)

theorem residual_mix [Fintype I] (r : FD I) (f : I → Ch A) :
    (mix r f).residual p = r.E fun i ↦ (f i).residual p := by
  simp only [residual,info_mix,FD.sub,FD.const]

theorem gain_mix [Fintype I] (r : FD I) (f : I → Ch A) (x : Ch A) :
    (mix r f).gain p x = r.E fun i ↦ (f i).gain p x := by
  simp only [gain_post,info_mix]
  exact FD.swap _ _ fun b i ↦ (f i).info (p.post x.law b)

theorem gain_mix_prior [Fintype I] (r : FD I) (f : I → Ch A) (y : Ch A) :
    y.gain p (mix r f) = r.E fun i ↦ y.gain p (f i) := by
  have he (x : Ch A) : y.gain p x = x.gain p y + y.info p - x.info p := by
    rw [gain,gain,info_swap,sub_add_cancel]
  simp only [he,gain_mix,info_mix,FD.add,FD.sub,FD.const]

end Ch
end
end Capacity

