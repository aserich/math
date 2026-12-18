import Selection.MulticolorBethe
import Selection.MulticolorScale
import Selection.BinaryUniqueness

/-! The invariant three- and four-community gap, conditional only
on the cited graph theorem and its KS specialization. -/
open Real Finset Filter Topology Selection Selection.Optimizers
noncomputable section
namespace Sparse.Potts
open SBM
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {θ d : ℝ}

theorem graph_zero (h : Parameters Q θ) (mss : MosselSlySohn Q θ)
    (hd : 0 < d) (hu : d < mssThreshold Q θ) :
    profile (Dist.uniform Q) (table Q 2 θ) (d/2) = 0 := by
  have he := tendsto_nhds_unique (information_formula h d hd) (((mss d hd).1 hu).2)
  rw [freeEnergy,Edges.symmetric_eq] at he
  linarith

theorem invariant_gap (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (hq : Fintype.card Q = 3 ∨ Fintype.card Q = 4) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (mss : MosselSlySohn Q θ) (ks : mssThreshold Q θ = (θ^2)⁻¹) :
    ∀ᶠ d : ℝ in 𝓝[<] ((θ^2)⁻¹), 0 < d ∧ d < (θ^2)⁻¹ ∧
      Tendsto (Statement.graph (Dist.uniform Q) (table Q 2 θ) (d/2)) atTop (𝓝 0) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, Bary (Dist.uniform Q) (trial Q r) ∧
        (∀ e : Equiv.Perm Q, rotated (trial Q r) e = trial Q r) ∧
        0 < Statement.J (Dist.uniform Q) (table Q 2 θ) (d/2) (trial Q r) := by
  have hn : 3 ≤ Fintype.card Q := by omega
  have hnr : (3:ℝ) ≤ Fintype.card Q := by exact_mod_cast hn
  have h : Parameters Q θ := ⟨by omega,(div_neg_of_neg_of_pos (by norm_num)
    (by linarith)).trans hθ.1,hθ.2,hθ.1.ne'⟩
  have hp := (admissible h.size (k:=2) le_rfl (θ:=θ) (by simpa using h.lo) h.hi).1
  obtain ⟨a,b,H,_⟩ := open_window hp
  filter_upwards [near_threshold hnr hθ] with d hd
  refine ⟨hd.1,hd.2.1,?_,?_⟩
  · rw [← graph_zero h mss hd.1 (ks.symm ▸ hd.2.1)]
    exact (optimum H (half_pos hd.1).le _).2
  filter_upwards [hd.2.2] with r hr
  refine ⟨bary _ _,invariant r,?_⟩
  rw [value_J,value_zero]
  exact hr.2.trans_le (trial_bound H hd.1.le ⟨hr.1.1.le,hr.1.2⟩)

end Sparse.Potts
