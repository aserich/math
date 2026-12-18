module
public import Erasure.Event

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {X I : Type} [Fintype X] [DecidableEq X] {C K : X → Prop}
    {A B : Finset X} {x y : X} {a b : ℝ} {n k d m u : ℕ}
open scoped Classical

def fits (A B : Finset X) (σ : Equiv.Perm X) := ∀ i ∈ A, σ.symm i ∈ B

theorem swap_images (hx : x ∉ A) (hy : y ∉ A) (B : Finset X) :
    chance (fits (insert y A) B) = chance (fits (insert x A) B) := by
  let f := fun σ => mark (fits (insert x A) B σ)
  refine Eq.trans ?_ (mean_left (Equiv.swap x y) f)
  refine Selection.Dist.eq _ fun σ => congrArg mark (propext ?_)
  rw [fits,fits,forall_mem_insert,forall_mem_insert]
  have hu (z) (hz : z ∈ A) :
      (Equiv.swap x y * σ).symm z = σ.symm z := by
    change σ.symm ((Equiv.swap x y).symm z) = _
    rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hz hx)
      (ne_of_mem_of_not_mem hz hy)]
  have he : (Equiv.swap x y * σ).symm x = σ.symm y := by
    change σ.symm ((Equiv.swap x y).symm x) = _
    rw [Equiv.symm_swap,Equiv.swap_apply_left]
  rw [he]
  exact and_congr_right fun _ => forall_congr' fun z =>
    forall_congr' fun hz => by rw [hu z hz]

theorem unplaced (A B : Finset X) (σ : Equiv.Perm X) :
    (∑ y ∈ Aᶜ, mark (fits (insert y A) B σ)) ≤ B.card * mark (fits A B σ) := by
  by_cases h : fits A B σ
  · have hh (y) : mark (fits (insert y A) B σ) ≤ mark (σ.symm y ∈ B) :=
      mark_mono (C := fun z => fits (insert z A) B σ) (K := fun z => σ.symm z ∈ B)
        (fun z hz => hz z (mem_insert_self _ _)) y
    have hu := sum_le_sum_of_subset_of_nonneg (f := fun y => mark (σ.symm y ∈ B))
      (subset_univ Aᶜ) fun _ _ _ => mark_nn _
    rw [show mark (fits A B σ) = 1 by simp [mark,h],mul_one]
    rw [Equiv.sum_comp σ.symm (fun y => mark (y ∈ B)),mark_card] at hu
    exact (sum_le_sum (fun y _ => hh y)).trans hu
  have he (y) : ¬ fits (insert y A) B σ := fun hr => h fun z hz => hr z (mem_insert_of_mem hz)
  simp [mark,h,he]

theorem place_one (hx : x ∉ A) (B : Finset X) :
    (Aᶜ.card:ℝ) * chance (fits (insert x A) B) ≤ B.card * chance (fits A B) := by
  have ht := (Selection.Dist.uniform (Equiv.Perm X)).mono (unplaced A B)
  rw [Selection.Dist.sum _ _ (fun σ y => mark (fits (insert y A) B σ)),Selection.Dist.left] at ht
  change (∑ y ∈ Aᶜ, chance (fits (insert y A) B)) ≤ _ at ht
  rw [sum_congr rfl (fun y hy => swap_images hx (mem_compl.mp hy) B),sum_const,nsmul_eq_mul] at ht
  exact ht


theorem many (A B : Finset X) (h : a ≥ 0)
    (hu : a * (Aᶜ.card:ℝ) ≥ B.card) (hp : Aᶜ.Nonempty) :
    chance (fits A B) ≤ a^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [chance,mark,fits]
  | @insert x A hx ih =>
    have hh : (insert x A)ᶜ ⊆ Aᶜ := compl_subset_compl.mpr (subset_insert _ _)
    have ht := hu.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hh)) h)
    have he := hp.mono hh
    have hr := ih ht he
    rw [card_insert_of_notMem hx,pow_succ']
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr he) : (0:ℝ) < Aᶜ.card)
    refine (place_one hx B).trans ?_
    have hf := mul_le_mul ht hr (chance_nn _) (mul_nonneg h (Nat.cast_nonneg _))
    exact hf.trans_eq (by ring)

end
end OnePool.Erasure
