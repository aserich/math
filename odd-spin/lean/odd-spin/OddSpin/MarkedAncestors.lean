module
public import OddSpin.SmallMarkLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A weak packet observed on a prescribed set of old paths
Reducing a product of spins modulo two lets us bound the effect of a
packet on a coloured observable by its effect on ordinary moments. -/
open Set OneStep
variable {l k n : ℕ} {a : ℝ} {ms : List ℝ} {A : Team} {T : Shape} {w : ℝ → ℝ}

lemma listed_good (hs : smallSet l A) (ht : Good l T) :
    Good A.card (pick A.card (listOf A) T) := by
  refine ⟨ht.toValid.pick_valid (fun _ h => hs _ (list_mem h)),?_⟩
  intro i hi j hj h
  rw [pick_at hi hj]
  exact ht.lt _ (hs _ (list_mem hi)) _ (hs _ (list_mem hj))
    (fun e => h (list_inj A hi hj e))

def oldSet (k l : ℕ) (A : Team) : Team :=
  (Finset.range l).filter (fun i => (i ∈ A ∧ ¬i<k) ∨ (i ∉ A ∧ i<k))

lemma old_count (k l : ℕ) (A : Team) : (oldSet k l A).card ≤ k + A.card := by
  have hs : oldSet k l A ⊆ Finset.range k ∪ A := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with h|h
    · exact Finset.mem_union.mpr (.inr h.1)
    exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr h.2))
  simpa only [Finset.card_range] using
    (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

lemma old_product (x : Mark ms) (k l : ℕ) (A : Team) (T : Shape) :
    obs x sign (old k sign) l A T = stamped x sign l (oldSet k l A) T := by
  apply agree_test
  intro i hi b
  by_cases h : i ∈ A <;> by_cases he : i < k <;> cases b <;>
    simp [marked,old,oldSet,hi,h,he,sign]

lemma Builds.spin_error (ho : ordered ms) {ha : Tiny a} {x : Hier (0::ms)}
    (hb : Builds ha (0::ms) n x w) (u : Roots ms) (hu : extend u (Kernel.unit (0::ms))=u)
    (ht : Good l T) :
    |moment (posterior (extend u x)) sign l T - moment (posterior u) sign l T| ≤
      n*(2^l*128*a^2) := by
  by_cases hl : l=0
  · simp [hl,moment]; positivity
  induction hb with
  | start => rw [hu]; simp
  | @next n x y w prev v z hv hp hn hz ih =>
    rw [show extend u (fuse (0::ms) x y) = extend (extend u x) (packet ha v) from
      by rw [packet_eq ha v y hp hn]; exact (fuse_assoc ..).symm]
    refine (abs_sub_le _ (moment (posterior (extend u x)) sign l T) _).trans
      ((add_le_add (post_bound ho ha _ _ (Nat.pos_of_ne_zero hl) ht) ih).trans_eq ?_)
    push_cast; ring

lemma Builds.old_error (ho : ordered ms) {ha : Tiny a} {x : Hier (0::ms)}
    (hb : Builds ha (0::ms) n x w) (u : Roots ms) (hu : extend u (Kernel.unit (0::ms))=u)
    (k : ℕ) (hi : A.card = 2) (ht : Good l T) :
    |obs (posterior (extend u x)) sign (old k sign) l A T -
      obs (posterior u) sign (old k sign) l A T| ≤ n*(2^(k+2)*128*a^2) := by
  let B := oldSet k l A
  have hs : smallSet l B := fun _ h => Finset.mem_range.mp (Finset.mem_filter.mp h).1
  have hh : B.card ≤ k+2 := hi ▸ old_count k l A
  rw [old_product,old_product,stamped_eq _ (levels_of_ordered ho).ok _ hs ht.1,
    stamped_eq _ (levels_of_ordered ho).ok _ hs ht.1]
  refine (hb.spin_error ho u hu (listed_good hs ht)).trans ?_
  gcongr; norm_num

def splitPair (A : Team) (T : Shape) := pick A.card (listOf A) T 0 1

lemma splitPair_mem (hs : smallSet l A) (hi : A.card=2) (ht : Good l T) :
    splitPair A T ∈ Ico (0:ℝ) 1 := by
  have h := listed_good hs ht
  exact ⟨h.nn _ _,h.lt 0 (by omega) 1 (by omega) (by decide)⟩

lemma mixed_at (ho : ordered ms) (x y : Mark ms) (k : ℕ) (hs : smallSet l A)
    (hi : A.card=2) (ht : Good l T) :
    mixed x sign y sign k l A T =
      obs x sign (old k sign) l A T * twice y (splitPair A T) := by
  have hu : Valid 2 (pick A.card (listOf A) T) := by
    nth_rw 1 [←hi]
    exact (listed_good hs ht).1
  rw [mixed_eq,stamped_eq _ (levels_of_ordered ho).ok _ hs ht.1,splitPair,twice,duo_at hu]
  exact congrArg (fun r => obs x sign (old k sign) l A T *
    moment y sign r (pick A.card (listOf A) T)) hi


end
end OddSpin.Layer
