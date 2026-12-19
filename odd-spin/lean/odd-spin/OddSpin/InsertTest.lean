module
public import OddSpin.FreshOps

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The two types of attachment in a group of old leaves -/

variable {X : Type} {ms : List ℝ} {n : ℕ} {u m : ℝ} {S : Team} {T U : Shape}

def extension (x : Tower X ms) (n : ℕ) (u : ℝ) (S : Team)
    (f : ℕ → X → ℝ) (v : X → ℝ) (U : Shape) :=
  yes (joins n U u S) * test x U (insert n S) (Function.update f n v)

lemma ext_reads (x : Tower X ms) (f : ℕ → X → ℝ) (v : X → ℝ) (hs : smallSet n S) :
    Reads (n+1) (u::ms) (extension x n u S f v) :=
  (reads_joins hs List.mem_cons_self).mul ((test_reads x _ (insert_small hs)).grow le_rfl
    fun _ hh => List.mem_cons_of_mem _ hh)

lemma newSplit (x : Tower X (m::ms)) (f : ℕ → X → ℝ) (v : X → ℝ)
    (hu : Valid (n+1) U) (he : Agrees n T U) (hm : m ≤ 1) (hs : smallSet n S) :
    test x U (insert n S) (Function.update f n v) =
      rest x T S f (cell U m S n) *
       branch x U (Function.update f n v) (insert n (cell U m S n)) := by
  have hn : insert n (cell U m S n) ∉ ((parts T m S).erase (cell U m S n)) := by
    intro hh
    exact (Nat.lt_irrefl n) (hs _ (part_sub (Finset.mem_erase.mp hh).2
      (Finset.mem_insert_self _ _)))
  rw [test,newParts hu he hm hs,Finset.prod_insert hn,mul_comm]
  apply congrArg (· * branch x U (Function.update f n v) (insert n (cell U m S n)))
  apply Finset.prod_congr rfl
  intro A ha
  apply Law.congr
  intro _
  exact test_agree_out _ he (hs.sub (part_sub (Finset.mem_erase.mp ha).2)) f v

lemma attach (x : Tower X (m::ms)) (f : ℕ → X → ℝ) (v : X → ℝ)
    (h : Valid n T) (hu : Valid (n+1) U) (he : Agrees n T U) (hle : u ≤ m)
    (hm : Allowed (m::ms)) (hs : smallSet n S) :
    extension x n u S f v U =
      (mean x v * test x T S f) *
        (yes (joins n U u S) - ∑ A ∈ parts T m S, yes (joins n U m A)) +
      ∑ A ∈ parts T m S,
        rest x T S f A * (kids x).avg (fun a => extension a n m A f v U) := by
  let C := cell U m S n
  have hnew := newSplit x f v hu he hm.head hs
  have hjoin (A : Team) (ha : A ∈ parts T m S) : joins n U m A ↔ C = A :=
    newCell hu he hm.head hs ha
  have hzero (A : Team) (ha : A ∈ parts T m S) (hne : A ≠ C) :
      yes (joins n U m A) = 0 := no_of (fun hh => hne ((hjoin A ha).mp hh).symm)
  have hzero' (A : Team) (ha : A ∈ parts T m S) (hne : A ≠ C) :
      rest x T S f A * (kids x).avg (fun a => extension a n m A f v U) = 0 := by
    simp [extension,hzero A ha hne]
  by_cases hc : C ∈ parts T m S
  · have hj := (hjoin C hc).mpr rfl
    have hj' : joins n U u S := by
      obtain ⟨i,hi,h'⟩ := hj
      exact ⟨i,part_sub hc hi,hle.trans h'⟩
    rw [Finset.sum_eq_single_of_mem C hc hzero,Finset.sum_eq_single_of_mem C hc hzero']
    simp only [extension,yes_of hj,yes_of hj',sub_self,mul_zero,zero_add,one_mul,hnew]
    rfl
  have hx : C = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hj,hh⟩ := mem_cell.mp hj
    obtain ⟨A,ha,hA⟩ := (covers h hm.head hs).all j hj
    exact hc ((hjoin A ha).mp ⟨j,hA,hh⟩ ▸ ha)
  rw [Finset.sum_eq_zero (fun A ha => hzero A ha (fun e => hc (e ▸ ha))),
    Finset.sum_eq_zero (fun A ha => hzero' A ha (fun e => hc (e ▸ ha)))]
  change test _ _ _ _ = rest _ _ _ _ C * branch _ _ _ (insert n C) at hnew
  rw [sub_zero,add_zero,extension,hnew]
  unfold rest
  rw [Finset.erase_eq_of_notMem hc,hx]
  simp only [show insert n (∅ : Team) = {n} from rfl,branch,test_single _ hm.tail hu (Nat.lt_succ_self n),
    Function.update_self]
  rw [mean,test]; ring


end
end OddSpin.Layer
