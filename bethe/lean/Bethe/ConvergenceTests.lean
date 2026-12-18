module
public import Bethe.WeakLocalLimits
public import Bethe.AtomicLimit
public import Bethe.VaryingProbability

@[expose] public section
namespace Bethe.Sampled
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree Bethe.Tree.Ball

/-- A countable class depending only on the proposed limiting tree and
the mark bound. It suffices for arbitrary bounded continuous ball tests. -/
abbrev Index := ℕ ⊕ ℕ × ℕ × ℕ × Option ℕ

variable (T : Tree) (W : ℝ)
def levels (j : ℕ) := (cuts_exist T W (bias_pos j)).choose
theorem regular (j : ℕ) : ∀ t ∈ levels T W j, t ∉ singular T :=
  (cuts_exist T W (bias_pos j)).choose_spec.1
theorem narrow (j : ℕ) : (thresholds (levels T W j)).Fine W (bias j) :=
  (cuts_exist T W (bias_pos j)).choose_spec.2

def focus : Option ℕ → ℕ → ℝ
  | none => fun _ => 1
  | some i => fun x => if x = i then 1 else 0

theorem focus_bd (i : Option ℕ) (x : ℕ) : |focus i x| ≤ 1 := by
  cases i
  · simp [focus]
  · simp only [focus];split <;> simp

theorem focus_atom (S : Tree) (P : Paint) (r i : ℕ) :
    S.test P r (focus (some i)) = CM.atom S P r i := by
  have he : MeasurableSet {v | S.code P r v = i} :=
    measurableSet_eq_fun (S.mcode P r) measurable_const
  have hh : (fun v => focus (some i) (S.code P r v)) =
      Set.indicator {v | S.code P r v = i} (1 : S.V → ℝ) := by
    funext v
    simp [focus,Set.indicator]
  rw [Tree.test,hh,integral_indicator_one he]
  rfl

def depth : Index → ℕ
  | .inl r => r
  | .inr (_,r,_,_) => r+1

def probe : Index → ∀ S : Tree, S.V → ℝ
  | .inl _ => fun _ _ => 1
  | .inr (j,r,n,i) => Tree.Ball.smooth (levels T W j) r n (focus i)

theorem probe_test (i : Index) : BallTest (depth i) 1 (probe T W i) := by
  rcases i with r|⟨j,r,n,i⟩
  · exact ⟨fun _ _ => by simp [probe],fun _ => measurable_const,fun _ _ ε he =>
      ⟨1,one_pos,fun _ _ _ => by simpa [probe] using he⟩⟩
  exact smooth_test _ _ _ (focus_bd i)

def target (i : Index) := ∫ v, probe T W i T v ∂T.μ

variable {T W} {G : ℕ → Graph} {M : ∀ n, Model (G n)}

def Passes {G : ℕ → Graph} (M : ∀ n, Model (G n)) (T : Tree) (W : ℝ) :=
  ∀ i, Tendsto (fun n => (M n).ballTest (depth i) (probe T W i)) atTop (𝓝 (target T W i))

theorem Passes.trees (h : Passes M T W) : TreeLike G := by
  intro r
  simpa [Model.ball_one,target,depth,probe] using (h (.inl r)).const_sub 1

theorem Passes.smoothed (h : Passes M T W) (j r n : ℕ) (i : Option ℕ) :
    Tendsto (fun k => sm (levels T W j) r (focus i) n (M k).unroll) atTop
      (𝓝 (sm (levels T W j) r (focus i) n T)) := by
  let t : Index := .inr (j,r,n,i)
  simpa only [sub_add_cancel,zero_add,t,probe,target,sm] using
    (h.trees.test_error (probe_test T W t) M).add (h t)

theorem Passes.atoms (h : Passes M T W) (j r i : ℕ) :
    Tendsto (fun k => CM.atom (M k).unroll (thresholds (levels T W j)) r i) atTop
      (𝓝 (CM.atom T (thresholds (levels T W j)) r i)) := by
  simp_rw [← focus_atom]
  let A := levels T W j
  let f := focus (some i)
  let g (n : ℕ) (S : Tree) := sm A r f n S
  let err (n : ℕ) (S : Tree) := 1 - sm A r (fun _ => 1) n S
  have he : Tendsto (fun n => err n T) atTop (𝓝 0) := by
    simpa [test] using (sm_limit (regular T W j) r one_bounded).const_sub 1
  have hh : Tendsto (fun n => g n T) atTop (𝓝 (T.test (thresholds A) r f)) :=
    sm_limit (regular T W j) r (focus_bd _)
  have ht (n : ℕ) : Tendsto (fun k => g n (M k).unroll) atTop (𝓝 (g n T)) :=
    h.smoothed j r n (some i)
  have hd (n : ℕ) : Tendsto (fun k => err n (M k).unroll) atTop (𝓝 (err n T)) :=
    (h.smoothed j r n none).const_sub 1
  have hl := hh.sub he
  have hu := hh.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine two_limits hl hu (fun n => (ht n).sub (hd n)) (fun n => (ht n).add (hd n))
    (fun n k => ?_) (fun n k => ?_)
  · exact sub_le_comm.mp (abs_sub_le_iff.mp (sm_gap (M k).unroll A r n (focus_bd _))).2
  exact sub_le_iff_le_add'.mp (abs_le.mp (sm_gap (M k).unroll A r n (focus_bd _))).2

theorem Passes.sequence {c : ℝ} (h : Passes M T W) (hc : ∀ k, (M k).c = c)
    (hb : ∀ k, (M k).Marks W) (hW : T.Bounded W) : TreeSequence M T c W := by
  refine ⟨hc,hb,hW,h.trees,?_⟩
  intro δ hδ
  obtain ⟨j,hj⟩ := (bias_lim.eventually (gt_mem_nhds hδ)).exists
  exact ⟨_,fun _ ha _ hb e => (narrow T W j _ ha _ hb e).trans hj,CM.observes (h.atoms j)⟩

end
end Bethe.Sampled
