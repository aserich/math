module

public import Capacity.Integer

/-! Unroll one output coordinate. A formula of size n has at most n
leaves and uses only binary addition, multiplication and supplied entries.
The bound deliberately permits recomputation of shared messages. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

inductive Formula {U : Type} (src : Set (U → ℕ)) : ℕ → (U → ℕ) → Prop
  | const (a : ℕ) (ha : a ≤ 1) : Formula src 1 (fun _ ↦ a)
  | input {f : U → ℕ} (h : f ∈ src) : Formula src 1 f
  | add {m n : ℕ} {f g : U → ℕ} (a : Formula src m f) (b : Formula src n g) :
    Formula src (m+n) (fun u ↦ f u+g u)
  | mul {m n : ℕ} {f g : U → ℕ} (a : Formula src m f) (b : Formula src n g) :
    Formula src (m+n) (fun u ↦ f u*g u)
  | more {m n : ℕ} {f : U → ℕ} (a : Formula src m f) (h : m ≤ n) : Formula src n f

namespace Formula
variable {U I A : Type} {src : Set (U → ℕ)} {n : ℕ} {f : U → ℕ}

theorem pos (a : Formula src n f) : 0 < n := by
  induction a <;> omega

theorem bound (a : Formula src n f) {B : ℕ} (hb : 2 ≤ B)
    (h : ∀ g ∈ src,∀ u,g u ≤ B) (u : U) : f u ≤ B^n := by
  induction a with
  | const _ ha => rw [pow_one];exact ha.trans (by omega)
  | input he => rw [pow_one];exact h _ he _
  | @add m n f g h₁ h₂ ih₁ ih₂ =>
    have h1 := Nat.pow_le_pow_right (by omega : 0 < B) h₁.pos
    have h2 := Nat.pow_le_pow_right (by omega : 0 < B) h₂.pos
    rw [pow_one] at h1 h2
    rw [pow_add]
    refine le_trans (Nat.add_le_add ih₁ ih₂) ?_
    nlinarith only [Nat.mul_le_mul (show 1 ≤ B^m-1 by omega) (show 1 ≤ B^n-1 by omega),
      show 2 ≤ B^m from hb.trans h1,show 2 ≤ B^n from hb.trans h2]
  | mul _ _ ih₁ ih₂ => rw [pow_add];exact Nat.mul_le_mul ih₁ ih₂
  | more _ he ih => exact ih.trans (Nat.pow_le_pow_right (by omega) he)

theorem zero (src : Set (U → ℕ)) (hn : 0 < n) :
    Formula src n (fun _ ↦ 0) := (const 0 (by decide)).more hn

theorem sum (s : Finset I) (f : U → I → ℕ) (hf : ∀ i, Formula src n (fun u ↦ f u i)) :
    Formula src (1+s.card*n) (fun u ↦ ∑ i ∈ s,f u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (src:=src) 0 (by decide))
  | @insert i s hi ih =>
    simp only [card_insert_of_notMem hi,sum_insert hi]
    refine ((hf i).add ih).more ?_
    ring_nf
    exact le_rfl

theorem prod (s : Finset I) (f : U → I → ℕ) (hf : ∀ i, Formula src n (fun u ↦ f u i)) :
    Formula src (1+s.card*n) (fun u ↦ ∏ i ∈ s,f u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (src:=src) 1 le_rfl)
  | @insert i s hi ih =>
    simp only [card_insert_of_notMem hi,prod_insert hi]
    refine ((hf i).mul ih).more ?_
    ring_nf
    exact le_rfl

variable [Fintype I] [Fintype A]

theorem row [DecidableEq I] (v b : B₂) (m : U → I → BP.Pair)
    (hm : ∀ i c,Formula src n (fun u ↦ m u i c)) (hn : 0 < n) :
    Formula src ((1+2^Fintype.card I*(1+Fintype.card I))*n)
      (fun u ↦ BP.rawRow v (m u) b) := by
  have he (a : I → B₂) :
      Formula src (1+Fintype.card I*n) (fun u ↦
        if b+Ch.par a=v then ∏ i,m u i (a i) else 0) := by
    by_cases h : b+Ch.par a=v
    · simp only [h,ite_true]
      exact prod univ (fun u i ↦ m u i (a i)) fun i ↦ hm i _
    simp only [h,ite_false]
    exact zero _ (by omega)
  refine (sum univ _ he).more ?_
  rw [card_univ,Fintype.card_fun,show Fintype.card B₂ = 2 from Fintype.card_fin _]
  rw [add_mul,one_mul,mul_assoc,add_mul,one_mul]
  exact Nat.add_le_add hn (Nat.mul_le_mul_left _ (Nat.add_le_add_right hn _))

theorem site (t : A → B₂) (s : I → A → B₂) (b : B₂) (l : U → A → ℕ)
    (m : U → I → BP.Pair) (hl : ∀ a,Formula src 1 fun u ↦ l u a)
    (hm : ∀ i c,Formula src n (fun u ↦ m u i c)) (hn : 0 < n) :
    Formula src ((1+Fintype.card A*(2+Fintype.card I))*n)
      (fun u ↦ BP.rawSite t s (l u) (m u) b) := by
  have he (a : A) :
      Formula src (1+(1+Fintype.card I*n)) (fun u ↦
        if t a = b then l u a * ∏ i,m u i (s i a) else 0) := by
    by_cases h : t a = b
    · simp only [h,ite_true]
      exact (hl a).mul (prod univ (fun u i ↦ m u i (s i a)) fun i ↦ hm i _)
    simp only [h,ite_false]
    exact zero _ (by omega)
  refine (sum univ _ he).more ?_
  rw [card_univ,add_mul,one_mul,mul_assoc,add_mul]
  exact Nat.add_le_add hn (Nat.mul_le_mul_left _ (by omega))

end Formula
end
end Capacity

