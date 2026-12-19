module

public import Capacity.Memoryless
public import Capacity.Packing
public import Capacity.Round

/-! Common time sharing and input shaping. The same schedule and maps
work simultaneously on every channel satisfying the cut inequalities. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace MAC

structure Design {ι : Type} (X : ι → Type) [∀ i,Fintype (X i)] where
  J : Type
  [finite : Fintype J]
  law : FD J
  use : J → Product X

attribute [instance] Design.finite

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
  [∀ i,Fintype (X i)]

def total (R : ι → ℝ) (S : Finset ι) := ∑ i ∈ S,R i

namespace Design
variable (D : Design X)

def rate (W : Ch (Input X)) (S : Finset ι) :=
  D.law.E fun j ↦ cut W (D.use j) S

def Good (W : Ch (Input X)) (R : ι → ℝ) (ρ : ℝ) :=
  ∀ S : Finset ι,S ≠ ∅ → total R S + ρ ≤ D.rate W S

theorem schedule {h B : ℕ} [NeZero B] (hh : (h+1)*Fintype.card D.J ≤ B) :
    ∃ p : Fin B → Product X, ∀ (W : Ch (Input X)) (S : Finset ι),
    (B:ℝ)*(share h * D.rate W S) ≤ cut (block W (Fin B)) (independent p) S := by
  obtain ⟨r,hr⟩ := Freq.exists_round D.law hh
  let j := r.shape (Fintype.card_fin B)
  refine ⟨fun i ↦ D.use (j i),fun W S ↦ ?_⟩
  let f := fun t ↦ cut W (D.use t) S
  have he : share h*D.rate W S ≤ r.law.E f := by
    unfold rate FD.E
    rw [mul_sum]
    exact sum_le_sum fun t _ ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hr t) (cut_nn _ _ _)
  have he' : (FD.unif (Fin B)).E (fun i ↦ f (j i)) = r.law.E f :=
    (FD.map_E _ j f).symm.trans (congrArg (fun q ↦ q.E f) (r.induced (Fintype.card_fin B)))
  rw [← he',FD.unif_E,Fintype.card_fin] at he
  rw [cut_block,mul_comm]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos B))).mp he

end Design

theorem product_dominates (p q : Product X) (h : ℕ)
    (hs : ∀ i a,share h*p i a ≤ q i a) (u : Input X) :
    share h ^ Fintype.card ι * FD.pi p u ≤ FD.pi q u := by
  have h1 : (∏ i : ι,share h * p i (u i)) ≤ ∏ i : ι,q i (u i) :=
    prod_le_prod₀ (fun i _ ↦ mul_nonneg (share_range h).1 ((p i).nn _)) (fun i _ ↦ hs i _)
  rwa [prod_mul_distrib,prod_const,card_univ] at h1

theorem attainable_shape [Nonempty ι] (P : Layout ι) (p : Product X) {h : ℕ}
    (hs : ∀ i,(h+1)*Fintype.card (X i) ≤ 2^P.n i) :
    ∃ f : ∀ i,P.Words i → X i,∀ (W : Ch (Input X)) (S : Finset ι),
      share h ^ Fintype.card ι * cut W p S ≤ P.I (P.shaped W f) S := by
  choose r hr using fun i ↦ Freq.exists_round (p i) (hs i)
  have hc (i : ι) : Fintype.card (P.Words i) = 2^P.n i := by
    simp [Layout.Words,Bits,B₂]
  let f := fun i ↦ (r i).shape (hc i)
  refine ⟨f,fun W S ↦ ?_⟩
  rw [Layout.shaped_cut]
  have he : (fun i ↦ (FD.unif (P.Words i)).map (f i)) = (fun i ↦ (r i).law) :=
    funext fun i ↦ (r i).induced (hc i)
  rw [he]
  have ht := share_range h
  exact cut_input _ _ _ _ ⟨pow_nonneg ht.1 _,pow_lt_one₀ ht.1 ht.2 Fintype.card_pos.ne'⟩
    (product_dominates _ _ h hr)

end MAC
end
end Capacity

