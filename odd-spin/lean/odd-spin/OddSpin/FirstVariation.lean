module
public import OddSpin.BranchMassRule

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # First variation on one cell of an ultrametric array -/

variable {X : Type} {ms : List ℝ} {n : ℕ} {u m t : ℝ} {S A : Team} {T : Shape}

def Levels (u : ℝ) : List ℝ → Prop
  | [] => u = 1
  | m :: ms => u ≤ m ∧ Levels m ms

lemma Levels.le (hh : Levels u ms) : u ≤ 1 := by
  induction ms generalizing u with
  | nil => exact le_of_eq hh
  | cons m ms ih => exact hh.1.trans (ih hh.2)

lemma Levels.ok (hh : Levels u ms) : Allowed ms := by
  induction ms generalizing u with
  | nil => simp [Allowed]
  | cons m ms ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hh.2.le
    exact ih hh.2 a ha

structure Good (n : ℕ) (T : Shape) : Prop extends Valid n T where
  lt : ∀ i < n, ∀ j < n, i ≠ j → T i j < 1

lemma good_ae (n : ℕ) : ∀ᵐ T ∂law n, Good n T := by
  have ha : ∀ᵐ T ∂law n, ∀ i < n, ∀ j < n, i ≠ j → T i j ≠ 1 := by
    simp only [ae_all_iff]
    intro i hi j hj h
    exact (marginal hi hj h).quasiMeasurePreserving.ae (by unfold Replica.unit; exact Measure.ae_ne _ 1)
  filter_upwards [ha,valid_ae n] with T ht h
  exact ⟨h,fun i hi j hj hn => lt_of_le_of_ne (h.le i j) (ht i hi j hj hn)⟩

lemma single_top (h : Good n T) (hs : group n T 1 S) : ∃ i, S = {i} := by
  obtain ⟨i,hi⟩ := (covers h.toValid le_rfl (range_small n)).ne _ hs
  refine ⟨i,Finset.eq_singleton_iff_unique_mem.mpr ⟨hi,?_⟩⟩
  intro j hj
  by_contra hne
  exact (h.lt j (group_sub hs j hj) i (group_sub hs i hi) hne).not_ge
    (parts_mem h.toValid hs hj hi)

def bulk (x : Tower X ms) (T : Shape) (S : Team) (f g : ℕ → X → ℝ) :=
  ∑ i ∈ S, test x T S (Function.update f i (g i))

def velocity (x : Tower X ms) (n : ℕ) (T : Shape) (u : ℝ) (S : Team)
    (f g : ℕ → X → ℝ) (v : X → ℝ) :=
  bulk x T S f g - u*mean x v*test x T S f - extra x n T u S f v

lemma leaf_vel (x : Tower X []) (h : Good n T) (hs : group n T 1 S)
    (f g : ℕ → X → ℝ) (v : X → ℝ) (i : ℕ) (hi : S={i}) :
    velocity x n T 1 S f (fun j a => g j a + v a * f j a) v = g i (atom x) := by
  subst S
  have hz : extra x n T 1 {i} f v = 0 := by
    let d := ∏ j ∈ insert n ({i}:Team), Function.update f n v j (atom x)
    change fresh n T (fun U => yes (joins n U 1 {i}) * d) = _
    simp_rw [mul_comm _ d]
    rw [fresh_scale,fresh_group h.toValid ⟨zero_le_one,le_rfl⟩ hs]
    simp
  simp [velocity,bulk,hz,mean,test]

lemma bulk_rule (x : Tower X (m::ms)) (f g : ℕ → X → ℝ)
    (h : Valid n T) (hm : m ≤ 1) (hs : smallSet n S) :
    bulk x T S f g = ∑ A ∈ parts T m S, rest x T S f A *
        (kids x).avg (fun y => bulk y T A f g) := by
  unfold bulk
  rw [← (covers h hm hs).sum]
  refine Finset.sum_congr rfl fun A ha => ?_
  rw [avg_sum (p:=fun i y => test y T A (Function.update f i (g i))),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => test_apply x _ h hm hs ha hi _


end
end OddSpin.Layer
