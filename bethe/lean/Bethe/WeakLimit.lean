module
public import Bethe.WeakTree

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

namespace Tree
open Ball
variable {T S : Tree} {U : ℕ → Tree} {A : Finset ℝ}

/-- Portmanteau step for the joint palette of all radii. -/
theorem Weak.threshold (h : T.Weak U) (hA : ∀ t ∈ A, t ∉ singular T) :
    T.Observes U (thresholds A) := by
  intro r f hf
  let g (n : ℕ) (S : Tree) := sm A r f n S
  let err (n : ℕ) (S : Tree) := 1 - sm A r (fun _ => 1) n S
  have he : Tendsto (fun n => err n T) atTop (𝓝 0) := by
    simpa [test] using (sm_limit hA r one_bounded).const_sub 1
  have hh : Tendsto (fun n => g n T) atTop (𝓝 (T.test (thresholds A) r f)) := sm_limit hA r hf
  have ht (n : ℕ) : Tendsto (fun i => g n (U i)) atTop (𝓝 (g n T)) :=
    h _ _ _ (smooth_test A r n hf)
  have he' (n : ℕ) : Tendsto (fun i => err n (U i)) atTop (𝓝 (err n T)) :=
    (h _ _ _ (smooth_test A r n one_bounded)).const_sub 1
  have hl := hh.sub he
  have hu := hh.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine two_limits hl hu (fun n => (ht n).sub (he' n)) (fun n => (ht n).add (he' n))
    (fun n i => ?_) (fun n i => ?_)
  · exact sub_le_comm.mp (abs_sub_le_iff.mp (sm_gap (U i) A r n hf)).2
  exact sub_le_iff_le_add'.mp (abs_le.mp (sm_gap (U i) A r n hf)).2

theorem Weak.local (h : T.Weak U) (W : ℝ) : T.Local U W := by
  intro δ hδ
  obtain ⟨A,hA,hp⟩ := cuts_exist T W hδ
  exact ⟨_,hp,h.threshold hA⟩

end Tree

/-- Weak convergence of the marked balls, jointly with convergence of
the probability of a cyclic ball to zero. The universal cover agrees on
every acyclic ball. No control of degree moments is needed. -/
theorem weak_tree_limits {G : ℕ → Graph} {M : ∀ n, Model (G n)} {T : Tree} {c W : ℝ}
    (hc : ∀ n, (M n).c = c) (hb : ∀ n, (M n).Marks W) (hW : T.Bounded W)
    (ht : TreeLike G) (hw : T.Weak (fun n => (M n).unroll)) :
    Tendsto (fun n => (M n).pressure) atTop (𝓝 (T.bethe c)) ∧
    Tendsto (fun n => (M n).bethe) atTop (𝓝 (T.bethe c)) :=
  (TreeSequence.mk hc hb hW ht (hw.local W)).limits

end
end Bethe
