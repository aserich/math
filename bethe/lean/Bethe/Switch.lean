module
public import Bethe.Cover
public import Bethe.Girth

@[expose] public section
namespace Bethe.Switch
noncomputable section
open Finset Real
open scoped Classical

variable {X : Type} {m k : ℕ}

abbrev Wiring (X : Type) (m : ℕ) := X → Equiv.Perm (Fin m)

def changeAt (e : X) (i j : Fin m) (σ : Wiring X m) : Wiring X m :=
  fun f => if f=e then (Equiv.swap i j).trans (σ f) else σ f

theorem twice (e : X) (i j : Fin m) (σ : Wiring X m) :
    changeAt e i j (changeAt e i j σ) = σ := by
  funext f; ext a
  by_cases h : f=e <;> simp [changeAt,h]

def switchAt (e : X) (i j : Fin m) : Equiv.Perm (Wiring X m) :=
  ⟨changeAt e i j,changeAt e i j,twice e i j,twice e i j⟩

def allHit (D : Finset (X × Fin m)) (T : Finset (Fin m)) (σ : Wiring X m) : Prop :=
  ∀ z ∈ D, σ z.1 z.2 ∈ T

def hit (D : Finset (X × Fin m)) (T : Finset (Fin m)) (σ : Wiring X m) : ℝ :=
  if allHit D T σ then 1 else 0

theorem nonneg (D : Finset (X × Fin m)) (T : Finset (Fin m)) (σ : Wiring X m) :
    0 ≤ hit D T σ := by unfold hit; split <;> norm_num

def fresh (D : Finset (X × Fin m)) := univ \ (D.image Prod.snd)

theorem fresh_size (D : Finset (X × Fin m)) :
    m ≤ (fresh D).card + D.card := by
  have h := card_sdiff_add_card_eq_card (subset_univ (D.image Prod.snd))
  rw [card_univ,Fintype.card_fin] at h
  exact h.ge.trans (Nat.add_le_add_left card_image_le _)

theorem switch_hit (D : Finset (X × Fin m)) (T : Finset (Fin m)) {e : X} {i j : Fin m}
    (he : (e,i) ∉ D) (hj : j ∈ fresh D) (σ : Wiring X m) :
    hit (insert (e,i) D) T (switchAt e i j σ) =
      if σ e j ∈ T then hit D T σ else 0 := by
  have heq (z : X × Fin m) (hz : z ∈ D) : changeAt e i j σ z.1 z.2 = σ z.1 z.2 := by
    obtain ⟨f,a⟩ := z
    by_cases hh : f=e
    · subst f
      have hi : a ≠ i := fun hi => he (hi ▸ hz)
      have hj' : a ≠ j := fun h => (mem_sdiff.mp hj).2 (mem_image.mpr ⟨_,hz,h⟩)
      simp [changeAt,Equiv.swap_apply_of_ne_of_ne hi hj']
    simp [changeAt,hh]
  have hiff : allHit (insert (e,i) D) T (switchAt e i j σ) ↔ σ e j ∈ T ∧ allHit D T σ := by
    change (∀ z ∈ insert (e,i) D, changeAt e i j σ z.1 z.2 ∈ T) ↔ _
    rw [forall_mem_insert]
    apply and_congr
    · simp [changeAt]
    unfold allHit
    exact forall_congr' fun z => forall_congr' fun hz => by rw [heq z hz]
  by_cases h : σ e j ∈ T <;> simp [hit,hiff,h]

theorem count_switch (D : Finset (X × Fin m)) (T : Finset (Fin m)) {e : X} {i : Fin m}
    (he : (e,i) ∉ D) (σ : Wiring X m) :
    ∑ j ∈ fresh D, hit (insert (e,i) D) T (switchAt e i j σ) ≤ T.card * hit D T σ := by
  let S := (fresh D).filter (fun j => σ e j ∈ T)
  have hS : S.card ≤ T.card := card_le_card_of_injOn (σ e)
    (fun _ h => (mem_filter.mp h).2) (σ e).injective.injOn
  calc
    _ = ∑ _j ∈ S, hit D T σ := by
      unfold S; rw [sum_filter]
      exact sum_congr rfl fun _ hj => switch_hit D T he hj σ
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (nonneg _ _ _)

variable [Fintype X]

theorem step (D : Finset (X × Fin m)) (T : Finset (Fin m)) {e : X} {i : Fin m}
    (he : (e,i) ∉ D) :
    (fresh D).card * (Dist.uniform (Wiring X m)).E (hit (insert (e,i) D) T) ≤
      T.card * (Dist.uniform (Wiring X m)).E (hit D T) := by
  have h := (Dist.uniform (Wiring X m)).mono (count_switch D T he)
  rw [Dist.sum,Dist.left] at h
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro j _
  exact (Dist.uniform_comp (switchAt e i j) (hit (insert (e,i) D) T)).symm

theorem probability [NeZero m] (hm : 2*k ≤ m) {D : Finset (X × Fin m)} (hd : D.card ≤ k)
    {T : Finset (Fin m)} (ht : T.card ≤ k) :
    (Dist.uniform (Wiring X m)).E (hit D T) ≤ (2*k/(m:ℝ)) ^ D.card := by
  have hp : (0:ℝ) < m := by exact_mod_cast (NeZero.pos m)
  induction D using Finset.induction_on with
  | empty =>
    have h : hit (∅ : Finset (X × Fin m)) T = fun _ => 1 := by ext; simp [hit,allHit]
    simp [h]
  | @insert z D hz ih =>
    obtain ⟨e,i⟩ := z
    rw [card_insert_of_notMem hz] at hd ⊢
    have ha := step D T hz
    have hb : (m:ℝ) ≤ 2 * (fresh D).card := by
      have := fresh_size D
      exact_mod_cast (show m ≤ 2*(fresh D).card by omega)
    have hn := (Dist.uniform _).nonneg (nonneg (insert (e,i) D) T)
    rw [pow_succ',div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (m:ℝ)]
    have hc := mul_le_mul_of_nonneg_right hb hn
    have hd' := mul_le_mul (show (T.card:ℝ) ≤ k by exact_mod_cast ht) (ih (by omega))
      ((Dist.uniform _).nonneg (nonneg D T)) (by positivity)
    linarith only [ha,hc,hd']

end
end Bethe.Switch
