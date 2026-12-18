import Selection.Detection

/-! The success half of Corollary 3 without an external threshold hypothesis.
Monotonicity is transported through the ordered Poisson representation. -/
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.SBM
open Edges
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {θ d : ℝ}

omit [DecidableEq Q] in
theorem oneEdge_pos (h : Parameters Q θ) : 0 < oneEdge Q θ := by
  have hp := sub_pos.mpr h.hi
  have hi := log_lt_sub_one_of_pos (inv_pos.mpr hp)
    (inv_ne_one.mpr (show 1-θ ≠ 1 by intro e; exact h.contrast (by linarith)))
  have ht := mul_lt_mul_of_pos_left hi hp
  rw [log_inv,mul_sub,mul_inv_cancel₀ hp.ne'] at ht
  have hx : 0 < phi (1-θ) := by unfold phi; linarith
  have hq : 0 < (Fintype.card Q:ℝ) := zero_lt_one.trans h.q
  have hh : oneEdge Q θ = (phi (withinWeight Q θ) +
      (Fintype.card Q-1:ℝ)*phi (1-θ))/Fintype.card Q := by
    unfold oneEdge phi withinWeight
    field_simp
    ring
  rw [hh]
  exact div_pos (add_pos_of_nonneg_of_pos (phi_nn h.pos.le)
    (mul_pos (sub_pos.mpr h.q) hx)) hq

theorem capacity_bound (h : Parameters Q θ) (hd : 0 < d) :
    d/2 * oneEdge Q θ - freeEnergy Q θ d ≤ entropy (Dist.uniform Q) := by
  let W := table (symmetric Q θ)
  have hw : ∀ i, 0 < W i := fun i => weight_pos h _ _
  have hh := information_profile (Dist.uniform Q) W hw (t:=d/2) (by positivity)
  have he : truth (Dist.uniform Q) W = oneEdge Q θ :=
    phi_mean θ (0 : Fin 2) 1 (by decide)
  rw [he] at hh
  apply le_of_tendsto hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  have he' : 0 ≤ W := fun i => (hw i).le
  have ht : 0 ≤ d/2 := by positivity
  rw [(Counts.series_bridge _ he' ht n).2,Statement.conditional_eq _ he' ht]
  apply sub_le_self
  apply div_nonneg _ (by positivity)
  exact (av_const _ 0).symm.trans_le (av_mono _ continuous_const entropy_ct Counts.ent_nn)

theorem divergence_mono (h : Parameters Q θ) {r : ℝ} (hr : 0 ≤ r) (hd : r ≤ d) :
    freeEnergy Q θ r ≤ freeEnergy Q θ d := by
  let W := table (symmetric Q θ)
  let p := Dist.uniform Q
  have hw : ∀ i, 0 < W i := fun i => weight_pos h _ _
  obtain ⟨a,b,H⟩ := has_window hw
  have ht := (Optimizers.Statement.regular p W hw).1
  apply le_of_tendsto_of_tendsto (ht (r/2) (by positivity))
    (ht (d/2) (by linarith))
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  unfold Statement.graph Statement.poisson
  simp only [Statement.draws_eq]
  change density p W (r/2) n ≤ density p W (d/2) n
  unfold density
  rw [show d/2 = r/2 + (d/2-r/2) by ring,graph_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (graph_valid H.one H.bound (by positivity)).cost_mono
    (graph_valid H.one H.bound (by linarith)) _

theorem onset_nonempty (h : Parameters Q θ) :
    {r : ℝ | 0 < r ∧ positiveFixed Q θ r}.Nonempty := by
  let H := entropy (Dist.uniform Q)
  have hH : 0 ≤ H := Counts.ent_nn _
  have hp := oneEdge_pos h
  let r := 2*(H+1)/oneEdge Q θ
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,(positive_iff h hr.le).mp ?_⟩
  have he : r/2 * oneEdge Q θ = H+1 := by unfold r; field_simp
  have hh := capacity_bound h hr
  rw [he] at hh
  change H+1 - _ ≤ H at hh
  linarith

theorem above_onset (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (θ d : ℝ) (h : Parameters Q θ) (hd : critical Q θ < d) :
    positiveFixed Q θ d ∧ Recovery Q θ d ∧
      Detection (graphLaw Q θ d) (nullLaw d) := by
  obtain ⟨r,⟨hr,hp⟩,hu⟩ := exists_lt_of_csInf_lt (onset_nonempty h) hd
  have hpos := hr.trans hu
  have hf := (positive_iff h hpos.le).mp
    (((positive_iff h hr.le).mpr hp).trans_le (divergence_mono h hr.le hu.le))
  exact ⟨hf,success h hpos hf⟩

end Sparse.SBM
