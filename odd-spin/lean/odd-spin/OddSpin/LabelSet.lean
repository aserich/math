module
public import OddSpin.Colors

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Sampling the coloured subarray -/

open Set
variable {X : Type} {ms : List ℝ} {A : Team} {n k : ℕ} {T : Shape}

def listOf (A : Team) (i : ℕ) :=
  if h : i < A.card then A.orderEmbOfFin rfl ⟨i,h⟩ else 0

lemma list_mem (hi : k<A.card) : listOf A k ∈ A := by
  rw [listOf,dite_eq_left hi]; exact Finset.orderEmbOfFin_mem .. 

lemma list_inj (A : Team) : InjOn (listOf A) (Iio A.card) := by
  intro i hi j hj he
  change i < A.card at hi
  change j < A.card at hj
  rw [listOf,dite_eq_left hi,listOf,dite_eq_left hj] at he
  exact congrArg Fin.val ((A.orderEmbOfFin rfl).injective he)

lemma list_eq (A : Team) : (Finset.range A.card).image (listOf A) = A := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact list_mem (Finset.mem_range.mp hj)
  rw [Finset.card_image_of_injOn,Finset.card_range]
  exact (list_inj A).mono (fun i hi => Finset.mem_range.mp hi)

lemma list_law (hs : smallSet n A) :
    MeasurePreserving (pick A.card (listOf A)) (law n) (law A.card) := by
  refine sample ?_ (fun i hi => hs _ (list_mem hi)) (list_inj A)
  exact (Finset.card_le_card (show A ⊆ Finset.range n from
    fun i hi => Finset.mem_range.mpr (hs i hi))).trans_eq (Finset.card_range n)

lemma stamped_eq (x : Tower X ms) (hm : Allowed ms) (v : X → ℝ)
    (hs : smallSet n A) (ht : Valid n T) :
    stamped x v n A T = moment x v A.card (pick A.card (listOf A) T) := by
  let f := marked (fun (_ : ℕ) (_ : X) => 1) A v
  have hl : A ⊆ Finset.range n := fun i hi => Finset.mem_range.mpr (hs i hi)
  change test x T (Finset.range n) f = _
  rw [test_restrict x hm ht (range_small n) hl (by intro i _ hi a; simp [f,marked,hi])]
  have hh := test_reindex (T:=pick A.card (listOf A) T) (U:=T) (S:=Finset.range A.card)
    (f:=fun _ => v) (g:=f) x ((list_inj A).mono (fun _ hi => Finset.mem_range.mp hi))
    (fun i hi j hj => pick_at (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
    (fun i hi a => by simp [f,marked,list_mem (Finset.mem_range.mp hi)])
  rw [list_eq] at hh
  exact hh.symm

lemma obs_le (x : Tower X ms) {D : X → ℝ} {f : ℕ → X → ℝ}
    (hd : ∀ a, |D a| ≤ 1) (hf : ∀ i a, |f i a| ≤ 1)
    (n : ℕ) (A : Team) (T : Shape) : |obs x D f n A T| ≤ 1 := by
  apply test_unit
  intro i _ z
  by_cases hi : i ∈ A
  · rw [marked,ite_eq_left hi,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hd z)).trans (hf i z)
  simpa [marked,hi] using hf i z

lemma old_le {σ : X → ℝ} (h : ∀ a, |σ a| ≤ 1) (k i : ℕ) (a : X) :
    |old k σ i a| ≤ 1 := by
  unfold old; split
  · exact h a
  simp


end
end OddSpin.Layer
