module
public import Bethe.Retention

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


/-- Local convergence to a tree: vanishing cyclic-ball frequency and
weak convergence of all marked, unordered tree observations. -/
def TreeLike (G : ℕ → Graph) :=
  ∀ r, Tendsto (fun n => (G n).badN r/(G n).n) atTop (𝓝 0)

structure TreeSequence {G : ℕ → Graph} (M : ∀ n, Model (G n)) (T : Tree) (c W : ℝ) : Prop where
  parameter : ∀ n, (M n).c = c
  bounded : ∀ n, (M n).Marks W
  target : T.Bounded W
  acyclic : TreeLike G
  converges : T.Local (fun n => (M n).unroll) W

theorem two_limits {L : ℝ} {f : ℕ → ℝ} {g h : ℕ → ℕ → ℝ} {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 L))
    (hg : ∀ d, Tendsto (g d) atTop (𝓝 (a d))) (hh : ∀ d, Tendsto (h d) atTop (𝓝 (b d)))
    (hl : ∀ d n, g d n ≤ f n) (hu : ∀ d n, f n ≤ h d n) :
    Tendsto f atTop (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨d,hd⟩ := (ha.eventually (lt_mem_nhds hz)).exists
    filter_upwards [(hg d).eventually (lt_mem_nhds hd)] with n hn
    exact lt_of_lt_of_le hn (hl d n)
  intro z hz
  obtain ⟨d,hd⟩ := (hb.eventually (gt_mem_nhds hz)).exists
  filter_upwards [(hh d).eventually (gt_mem_nhds hd)] with n hn
  exact lt_of_le_of_lt (hu d n) hn

namespace TreeSequence
variable {G : ℕ → Graph} {M : ∀ n, Model (G n)} {T : Tree} {c W : ℝ}


theorem positive (h : TreeSequence M T c W) : 0 < c := (M 0).hc.trans_eq (h.parameter 0)

theorem retained_bethe (h : TreeSequence M T c W) (d : ℕ) :
    Tendsto (fun n => ((M n).retain ((G n).kept d)).bethe) atTop (𝓝 ((T.cut d).best c)) := by
  refine (h.converges.best_cut h.positive h.target (fun n => (M n).unroll_bounded (h.bounded n)) d).congr' ?_
  refine Eventually.of_forall fun n => ?_
  simpa only [h.parameter n] using (M n).cut_best d

theorem retained_gap (h : TreeSequence M T c W) (d : ℕ) :
    Tendsto (fun n => ((M n).retain ((G n).kept d)).pressure -
      ((M n).retain ((G n).kept d)).bethe) atTop (𝓝 0) := by
  apply vanishes (C:=upperC d c) (fun n => sub_nonneg.mpr ((M n).retain _).lower_bound)
  intro R hR
  refine ⟨_,h.acyclic (2*R+6),Eventually.of_forall fun n => ?_⟩
  let U := (M n).retain ((G n).kept d)
  have he : U.c = c := h.parameter n
  have ha := (U.finite_upper ((G n).kept_cap d) hR).1
  rw [he] at ha
  refine (sub_le_iff_le_add'.mpr ha).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (Graph.sub_bad _ _) (G n).n_pos.le)) ?_)
  rw [← he]
  exact (U.upperC_pos d).le

theorem retained_pressure (h : TreeSequence M T c W) (d : ℕ) :
    Tendsto (fun n => ((M n).retain ((G n).kept d)).pressure) atTop (𝓝 ((T.cut d).best c)) := by
  simpa only [sub_add_cancel,zero_add] using (h.retained_gap d).add (h.retained_bethe d)

theorem bethe_limit (h : TreeSequence M T c W) :
    Tendsto (fun n => (M n).bethe) atTop (𝓝 (T.bethe c)) := by
  rw [Tree.bethe_eq h.positive h.target]
  have ha := Tree.optimum_limit h.positive h.target
  have hb := ha.sub (T.affected_limit.mul_const (log (1+c)))
  rw [zero_mul,sub_zero] at hb
  refine two_limits hb ha (fun d => (h.retained_bethe d).sub
    ((h.converges.affected d).mul_const (log (1+c)))) h.retained_bethe ?_
      (fun d n => ((M n).lost d).2.2.1)
  intro d n
  rw [← h.parameter n]
  exact sub_le_iff_le_add.mpr ((M n).lost d).2.2.2

/-- Theorem 1, both limits. No condition on the degree means. -/
theorem limits (h : TreeSequence M T c W) :
    Tendsto (fun n => (M n).pressure) atTop (𝓝 (T.bethe c)) ∧
    Tendsto (fun n => (M n).bethe) atTop (𝓝 (T.bethe c)) := by
  refine ⟨?_,h.bethe_limit⟩
  have hu := Tree.optimum_limit h.positive h.target
  rw [← Tree.bethe_eq h.positive h.target] at hu
  exact two_limits tendsto_const_nhds hu (fun _ => h.bethe_limit) h.retained_pressure
    (fun _ n => (M n).lower_bound) (fun d n => ((M n).lost d).1)

end TreeSequence
end
end Bethe
