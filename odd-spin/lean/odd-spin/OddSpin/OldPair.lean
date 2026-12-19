module
public import OddSpin.ResponseBound

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The second coefficient on two old leaves -/

open Moment OneStep Set
variable {i j n : ℕ} {ms : List ℝ} {T : Shape} {A : Team}

def pairIndices (i j a : ℕ) := if a = 0 then i else j

lemma pick_pair (h : Valid n T) (hi : i<n) (hj : j<n) : Valid 2 (pick 2 (pairIndices i j) T) :=
  h.pick_valid fun _ _ => by unfold pairIndices; split <;> assumption

lemma two_test (x : Spin ms) (h : Valid n T)
    (hi : i<n) (hj : j<n) (he : i≠j) :
    test x T {i,j} (fun _ => sign) = Moment.pair (vec x) (T i j) := by
  have hi' : InjOn (pairIndices i j) (↑(Finset.range 2) : Set ℕ) := by
    intro a ha b hb
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    interval_cases a <;> interval_cases b <;> simp [pairIndices,he,Ne.symm he]
  have hx := test_reindex (T:=pick 2 (pairIndices i j) T) (U:=T)
    (f:=fun _ => sign) (g:=fun _ => sign) x hi'
    (fun _ ha _ hb => pick_at (Finset.mem_range.mp ha) (Finset.mem_range.mp hb))
    (fun _ _ _ => rfl)
  rw [show (Finset.range 2).image (pairIndices i j) = {i,j} by
    rw [show Finset.range 2 = {0,1} by decide]; simp [pairIndices]] at hx
  rw [← hx]
  have hn := duo_at (pick_pair h hi hj)
  rw [show pick 2 (pairIndices i j) T 0 1 = T i j by
    rw [pick_at (by decide) (by decide)]; rfl] at hn
  rw [← hn]
  rfl

lemma stamped_pair (x : Spin ms) (hm : Allowed ms) (h : Valid n T)
    (hi : i<n) (hj : j<n) (he : i≠j) :
    stamped x sign n {i,j} T = Moment.pair (vec x) (T i j) := by
  unfold stamped obs
  have hh : ({i,j}:Team) ⊆ Finset.range n := by intro k hk; simpa using (show k<n from by simp at hk; rcases hk with rfl|rfl <;> assumption)
  rw [test_restrict x hm h (range_small n) hh (by intro k _ hk a; simp [marked,hk]),
    ← two_test x h hi hj he]
  apply agree_test
  intro k hk a
  simp [marked,hk]

def remain (A : Team) := (Finset.range 2 \ A) ∪ (A \ Finset.range 2)

lemma old_obs (x : Spin ms) (hm : Allowed ms) (h : Valid n T)
    (hn : 2 ≤ n) (hs : smallSet n A) :
    obs x sign (old 2 sign) n A T = test x T (remain A) (fun _ => sign) := by
  have hh : remain A ⊆ Finset.range n :=
    Finset.union_subset ((Finset.sdiff_subset).trans (Finset.range_mono hn))
      (Finset.sdiff_subset.trans (fun i hi => Finset.mem_range.mpr (hs i hi)))
  have he (i : ℕ) (a : Bool) : marked (old 2 sign) A sign i a =
      if i ∈ remain A then sign a else 1 := by
    by_cases hA : i ∈ A <;> by_cases hi : i<2 <;>
      simp [marked,old,remain,hA,hi,s_square]
  unfold obs
  rw [test_restrict x hm h (range_small n) hh (by intro i _ hi a; rw [he,ite_eq_right hi])]
  exact agree_test _ _ fun i hi a => by rw [he,ite_eq_left hi]

lemma contrast_two (x y z : Spin ms) (hm : Allowed ms) (h : Valid n T) (hn : 2 ≤ n)
    (hi : i<n) (hj : j<n) (he : i≠j) :
    contrast x y z 2 n {i,j} T =
      test x T (remain {i,j}) (fun _ => sign) * Moment.pair (vec z-vec y) (T i j) := by
  have hs : smallSet n {i,j} := by simp [smallSet,hi,hj]
  rw [contrast,mixed_eq,mixed_eq,stamped_pair z hm h hi hj he,
    stamped_pair y hm h hi hj he,old_obs x hm h hn hs,← mul_sub]
  rfl


end
end OddSpin.Layer
