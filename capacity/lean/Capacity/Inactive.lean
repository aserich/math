module

public import Capacity.Facet
public import Capacity.Design

/-! A user with no payload has a known visible word. Including that
word in the local observation discharges all inactive constraints. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible) (A : Finset ι)

def augment := (Ch.see (P.other A)).pair Q

theorem merge_rest (S : Finset ι) :
    Ch.see (P.other (S ∩ A)) ≤ (Ch.see (P.other S)).pair (Ch.see (P.other A)) := by
  let f (z : (P.Other S → B₂) × (P.Other A → B₂)) (j : P.Other (S ∩ A)) :=
    if h : j.val.1 ∈ S then z.2 ⟨j.val,fun ha ↦ j.property (mem_inter.mpr ⟨h,ha⟩)⟩
    else z.1 ⟨j.val,h⟩
  refine le_trans (Ch.see_of f ?_) (Ch.see_pair (P.other S) (P.other A)).2
  intro u
  funext j
  unfold f
  split <;> rfl

theorem cut_augment (S : Finset ι) :
    P.I Q (S ∩ A) + ∑ i ∈ S \ A,(P.n i:ℝ) ≤ P.I (P.augment Q A) S := by
  let L := Ch.see (P.other S)
  let R := Ch.see (P.other A)
  have he : (L.pair R).pair Q ≤ L.pair (R.pair Q) := by
    refine Ch.proj (x:=(L.pair R).pair Q) (y:=L.pair (R.pair Q))
      (fun z ↦ ((z.1,z.2.1),z.2.2)) ?_
    intro u f
    simp only [Ch.pair_E]
  have hi := Ch.info_mono P.prior
    ((Ch.pair_mono (P.merge_rest A S) (le_refl Q)).trans he)
  have ht : (Ch.see (P.other (S ∩ A))).info P.prior =
      L.info P.prior + ∑ i ∈ S \ A,(P.n i:ℝ) := by
    unfold L
    rw [Ch.info_see,Ch.info_see,prior_other_ent,prior_other_ent,
      show (∑ i ∈ S \ A,(P.n i:ℝ)) = ∑ i,if i ∈ S \ A then (P.n i:ℝ) else 0
        from by rw [← sum_filter];apply sum_congr _ (fun _ _ ↦ rfl);ext;simp,← sum_add_distrib]
    apply Fintype.sum_congr
    intro i
    by_cases h : i ∈ S <;> by_cases k : i ∈ A <;> simp [h,k]
  change ((Ch.see (P.other (S ∩ A))).pair Q).info P.prior -
    (Ch.see (P.other (S ∩ A))).info P.prior + _ ≤ (L.pair (R.pair Q)).info P.prior - L.info P.prior
  linarith only [hi,ht]

theorem inactive (hd : 11 ≤ P.d)
    (hs : ∀ S : Finset ι,S ≠ ∅ → S ⊆ A → 10 ≤ P.slack Q S) :
    P.Meets (P.augment Q A) 10 := by
  intro S hS
  have he (i : ι) : 10 ≤ (P.n i:ℝ) - P.k i := by
    have hu := Nat.mul_le_mul_left (P.k i) hd
    have hv := P.hk i
    rw [le_sub_iff_add_le]
    unfold n
    exact_mod_cast (show 10+P.k i ≤ P.k i * P.d by omega)
  have hx : P.slack Q (S ∩ A) + ∑ i ∈ S \ A, ((P.n i:ℝ) - P.k i) ≤
      P.slack (P.augment Q A) S := by
    rw [slack,slack,sum_sub_distrib]
    have hb := sum_inter_add_sum_sdiff S A (fun i ↦ (P.k i:ℝ))
    linarith only [hb,P.cut_augment Q A S]
  refine le_trans ?_ hx
  by_cases h : S ∩ A = ∅
  · have hn : (S \ A).Nonempty := by
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hS
      exact ⟨i,mem_sdiff.mpr ⟨hi,fun hh ↦ notMem_empty i (h ▸ mem_inter.mpr ⟨hi,hh⟩)⟩⟩
    obtain ⟨i,hi⟩ := hn
    rw [h,slack_empty,zero_add]
    exact (he i).trans (single_le_sum (fun j _ ↦ le_trans (by norm_num : (0:ℝ) ≤ 10) (he j)) hi)
  exact (hs _ h inter_subset_right).trans (le_add_of_nonneg_right
    (sum_nonneg fun j _ ↦ le_trans (by norm_num : (0:ℝ) ≤ 10) (he j)))

end Layout

namespace MAC
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i,Fintype (X i)]

def active (R : ι → ℝ) := univ.filter (fun i ↦ 0 < R i)
def positive (R : ι → ℝ) (i : ι) := if 0 < R i then R i else 1

omit [Fintype ι] [DecidableEq ι] in
theorem positive_pos (R : ι → ℝ) (i : ι) : 0 < positive R i := by
  unfold positive
  split <;> first | assumption | norm_num

omit [DecidableEq ι] in
theorem total_active (R : ι → ℝ) (S : Finset ι) (h : S ⊆ active R) :
    total (positive R) S = total R S :=
  sum_congr rfl fun _i hi ↦ ite_eq_left (mem_filter.mp (h hi)).2

def Design.Interior (D : Design X) (W : Ch (Input X)) (R : ι → ℝ) (ρ : ℝ) :=
  ∀ S : Finset ι,S ≠ ∅ → S ⊆ active R → total R S + ρ ≤ D.rate W S

end MAC
end
end Capacity

