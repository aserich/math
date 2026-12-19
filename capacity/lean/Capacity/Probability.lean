module

public import Capacity.Local

/-! Probability on finite sets. Every expectation below is a finite sum,
including those for conditional data with zero-probability outcomes. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

abbrev B₂ := Fin 2

structure FD (A : Type) [Fintype A] where
  mass : A → ℝ
  nn : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace FD

variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C]
instance : CoeFun (FD A) (fun _ ↦ A → ℝ) := ⟨FD.mass⟩
variable (p : FD A) (q : FD B)

@[ext] theorem ext {p q : FD A} (h : ∀ a, p a = q a) : p = q := by
  cases p
  cases q
  congr
  exact funext h

@[simp] theorem one : ∑ a, p a = 1 := p.total

theorem le_one (a : A) : p a ≤ 1 :=
  (single_le_sum (f:=p.mass) (fun j _ ↦ p.nn j) (mem_univ a)).trans_eq p.one

theorem exists_pos : ∃ a, 0 < p a := by
  by_contra! h
  have t := sum_eq_zero (s:=univ) (f:=p.mass)
    (fun a _ ↦ le_antisymm (h a) (p.nn a))
  simp at t

def E (f : A → ℝ) : ℝ := ∑ a, p a * f a

theorem agree {f g : A → ℝ} (h : ∀ a, f a = g a) : p.E f = p.E g :=
  congrArg p.E (funext h)

theorem agree_pos {f g : A → ℝ} (h : ∀ a, 0 < p a → f a = g a) : p.E f = p.E g := by
  apply Fintype.sum_congr
  intro a
  rcases (p.nn a).eq_or_lt with he|ha
  · rw [← he, zero_mul, zero_mul]
  rw [h a ha]

theorem mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : p.E f ≤ p.E g :=
  sum_le_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (p.nn a))

theorem mono_pos {f g : A → ℝ} (h : ∀ a, 0 < p a → f a ≤ g a) : p.E f ≤ p.E g := by
  apply sum_le_sum
  intro a _
  rcases (p.nn a).eq_or_lt with he|ha
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h a ha) ha.le

@[simp] theorem const (c : ℝ) : p.E (fun _ ↦ c) = c := by
  unfold E
  rw [← Finset.sum_mul, p.one, one_mul]

theorem nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ p.E f :=
  (p.const 0).symm.trans_le (p.mono h)

theorem le {f : A → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : p.E f ≤ a :=
  (p.mono h).trans_eq (p.const a)

theorem ge {f : A → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ p.E f :=
  (p.const a).symm.trans_le (p.mono h)

theorem range {f : A → ℝ} {a b : ℝ} (h : ∀ i, f i ∈ Set.Icc a b) : p.E f ∈ Set.Icc a b :=
  ⟨p.ge fun i ↦ (h i).1, p.le fun i ↦ (h i).2⟩

theorem sub (f g : A → ℝ) : p.E (fun a ↦ f a - g a) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem add (f g : A → ℝ) : p.E (fun a ↦ f a + g a) = p.E f + p.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem mul_right (f : A → ℝ) (c : ℝ) :
    p.E (fun a ↦ f a * c) = p.E f * c := by
  simp only [E, Finset.sum_mul, mul_assoc]

theorem mul_left (c : ℝ) (f : A → ℝ) :
    p.E (fun a ↦ c * f a) = c * p.E f := by
  unfold E
  rw [Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun _ ↦ mul_left_comm _ _ _

theorem div (f : A → ℝ) (c : ℝ) : p.E (fun a ↦ f a / c) = p.E f / c := by
  simp only [div_eq_mul_inv,mul_right]

theorem sum (s : Finset I) (f : A → I → ℝ) :
    p.E (fun a ↦ ∑ i ∈ s, f a i) = ∑ i ∈ s, p.E (fun a ↦ f a i) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem swap (f : A → B → ℝ) :
    p.E (fun a ↦ q.E (f a)) = q.E (fun b ↦ p.E (fun a ↦ f a b)) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun _ ↦ Fintype.sum_congr _ _ fun _ ↦ mul_left_comm _ _ _

theorem abs_le (f : A → ℝ) : |p.E f| ≤ p.E (fun a ↦ |f a|) := by
  unfold E
  exact (abs_sum_le_sum_abs _ _).trans_eq (Fintype.sum_congr _ _ fun a ↦ by
    rw [abs_mul,abs_of_nonneg (p.nn a)])

theorem exists_le (f : A → ℝ) : ∃ a, f a ≤ p.E f := by
  by_contra! h
  obtain ⟨b,hb⟩ := p.exists_pos
  have ht := sum_lt_sum (s:=univ) (fun a _ ↦ mul_le_mul_of_nonneg_left (h a).le (p.nn a))
    ⟨b,mem_univ _,mul_lt_mul_of_pos_left (h b) hb⟩
  exact lt_irrefl _ ((p.const _).symm.trans_lt
    (show p.E (fun _ ↦ p.E f) < p.E f from ht))

def unif (A : Type) [Fintype A] [Nonempty A] : FD A where
  mass _ := (Fintype.card A : ℝ)⁻¹
  nn _ := by positivity
  total := by simp

theorem unif_E [Nonempty A] (f : A → ℝ) :
    (unif A).E f = (∑ a, f a) / Fintype.card A := by
  change (∑ a, (Fintype.card A : ℝ)⁻¹ * f a) = _
  rw [← Finset.mul_sum, div_eq_inv_mul]

theorem unif_pos [Nonempty A] (x : A) : 0 < unif A x := by
  change 0 < (Fintype.card A : ℝ)⁻¹
  positivity

theorem fair_E (f : B₂ → ℝ) : (unif B₂).E f = (f 0 + f 1)/2 := by
  rw [unif_E,Fin.sum_univ_two]
  norm_num [B₂]

def pure (x : A) : FD A := by
  classical
  exact ⟨fun y ↦ if x = y then 1 else 0, fun _ ↦ by split <;> simp, by simp⟩

@[simp] theorem pure_apply (x y : A) [DecidableEq A] :
    pure x y = if x=y then 1 else 0 := by
  simp only [pure]
  split <;> simp_all

@[simp] theorem pure_E (x : A) (f : A → ℝ) : (pure x).E f = f x := by
  classical
  simp [E,ite_mul]

theorem single (x : A) [DecidableEq A] : p.E (fun y ↦ if y=x then 1 else 0) = p x := by
  simp [E,mul_ite]

theorem ext_E {p q : FD A} (h : ∀ f, p.E f = q.E f) : p = q := by
  classical
  exact ext fun a ↦ by rw [← p.single a, h, q.single]

def bind (k : A → FD B) : FD B where
  mass b := p.E fun a ↦ k a b
  nn _ := p.nonneg fun a ↦ (k a).nn _
  total := by
    change (∑ b, p.E fun a ↦ k a b) = 1
    rw [← p.sum univ (fun a b ↦ k a b)]
    simp

theorem bind_apply (k : A → FD B) (b : B) : p.bind k b = p.E fun a ↦ k a b := rfl

@[simp] theorem bind_E (k : A → FD B) (f : B → ℝ) :
    (p.bind k).E f = p.E fun a ↦ (k a).E f := by
  change (∑ b, p.E (fun a ↦ k a b)*f b) = _
  simp only [← mul_right]
  rw [← p.sum univ (fun a b ↦ k a b*f b)]
  rfl

theorem bind_assoc (k : A → FD B) (l : B → FD C) :
    (p.bind k).bind l = p.bind fun a ↦ (k a).bind l :=
  ext_E fun f ↦ by simp

@[simp] theorem bind_pure : p.bind pure = p := ext_E fun f ↦ by simp

@[simp] theorem pure_bind (x : A) (k : A → FD B) : (pure x).bind k = k x :=
  ext_E fun f ↦ by simp

theorem bind_const (q : FD B) : p.bind (fun _ ↦ q) = q :=
  ext_E fun f ↦ by simp

def map (f : A → B) : FD B := p.bind (fun a ↦ pure (f a))

@[simp] theorem map_E (f : A → B) (g : B → ℝ) : (p.map f).E g = p.E fun a ↦ g (f a) := by
  simp [map]

@[simp] theorem map_id : p.map id = p := ext_E fun f ↦ by simp

theorem map_map (f : A → B) (g : B → C) : (p.map f).map g = p.map (fun a ↦ g (f a)) :=
  ext_E fun h ↦ by simp

theorem map_apply (f : A → B) (b : B) [DecidableEq B] :
    p.map f b = ∑ a, if f a = b then p a else 0 := by
  simp only [map,bind_apply,E,pure_apply,mul_ite,mul_one,mul_zero]

theorem map_pos (f : A → B) (a : A) (ha : 0 < p a) : 0 < p.map f (f a) := by
  classical
  rw [map_apply]
  exact sum_pos' (fun i _ ↦ by split <;> [apply p.nn; exact le_rfl]) ⟨a,mem_univ _,by simpa⟩

theorem map_apply_inj (f : A → B) (hf : Function.Injective f) (a : A) :
    p.map f (f a) = p a := by
  classical
  simp [map_apply,hf.eq_iff]

theorem unif_map_equiv [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (unif A).map e = unif B := by
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [map_apply_inj _ _ e.injective]
  change ((Fintype.card A:ℝ)⁻¹) = ((Fintype.card B:ℝ)⁻¹)
  rw [Fintype.card_congr e]

def join (k : A → FD B) : FD (A × B) where
  mass x := p x.1 * k x.1 x.2
  nn x := mul_nonneg (p.nn x.1) ((k x.1).nn x.2)
  total := by simp only [Fintype.sum_prod_type,← Finset.mul_sum,one,mul_one]

theorem join_apply (k : A → FD B) (a : A) (b : B) : p.join k (a,b) = p a*k a b := rfl

@[simp] theorem join_E (k : A → FD B) (f : A × B → ℝ) :
    (p.join k).E f = p.E fun a ↦ (k a).E fun b ↦ f (a,b) := by
  simp only [E,Fintype.sum_prod_type,join,Finset.mul_sum,mul_assoc]

@[simp] theorem join_fst (k : A → FD B) : (p.join k).map Prod.fst = p := by
  apply ext_E
  simp

@[simp] theorem join_snd (k : A → FD B) : (p.join k).map Prod.snd = p.bind k := by
  apply ext_E
  simp

def tensor : FD (A × B) := p.join (fun _ ↦ q)

theorem tensor_apply (a : A) (b : B) : p.tensor q (a,b) = p a*q b := rfl

@[simp] theorem tensor_E (f : A × B → ℝ) :
    (p.tensor q).E f = p.E fun a ↦ q.E fun b ↦ f (a,b) := p.join_E _ _

theorem tensor_swap : (p.tensor q).map Prod.swap = q.tensor p := by
  apply ext_E
  intro f
  simp only [map_E,tensor_E]
  exact p.swap q fun a b ↦ f (b,a)

theorem unif_tensor [Nonempty A] [Nonempty B] :
    (unif A).tensor (unif B) = unif (A × B) := by
  ext ⟨a,b⟩
  change (Fintype.card A:ℝ)⁻¹*(Fintype.card B:ℝ)⁻¹ = (Fintype.card (A × B):ℝ)⁻¹
  rw [Fintype.card_prod,Nat.cast_mul,mul_inv]

end FD
end
end Capacity

