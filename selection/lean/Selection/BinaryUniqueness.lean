import Selection.Detection
import Dilute.Tree

/-! No exceptional point in the balanced two-community model. -/
open Selection Selection.Optimizers Selection.Dilute Real Finset Filter Topology
noncomputable section
namespace Sparse.SBM
variable {θ d : ℝ} {μ ν : Trial Bool}

theorem binary_table (θ : ℝ) : Edges.table (Edges.symmetric Bool θ) = W θ := by
  ext i
  simp only [Edges.table,Edges.symmetric,W,Fintype.card_bool]
  split <;> norm_num
  ring

theorem kesten_bound (h : Parameters Bool θ) : |θ| ∈ Set.Ioo (0:ℝ) 1 := by
  have hh : -1 < θ := by have hh := h.lo; norm_num at hh; exact hh
  exact ⟨abs_pos.mpr h.contrast,abs_lt.mpr ⟨hh,h.hi⟩⟩

/-- The two cited inputs are deliberately separate. The first is a statement
about the mutual-information deficit at positive degree, the second about
a binary symmetric broadcast tree with Poisson offspring. -/
theorem binary_unique (h : Parameters Bool θ) (hd : 0 < d)
    (mss : MosselSlySohn Bool θ) (ks : mssThreshold Bool θ = (θ^2)⁻¹)
    (yp : YuPolyanskiy d ((1-θ)/2)) :
    ∃! μ, Optimizers.Statement.Maximizes prior (W θ) (d/2) μ := by
  have ha := kesten_bound h
  have H := Binary.window ha.2
  have ht : 0 < d/2 := by positivity
  obtain ⟨μ,hμ,_⟩ := distinguished H (by linarith [ha.1]) (by decide)
    ht.le (optimum H ht.le prior).1
  unfold Optimizers.Statement.Maximizes
  simp_rw [← attains_iff H ht.le]
  refine ⟨μ,hμ.1,?_⟩
  intro ν hν
  have ht' (ξ : Trial Bool) (hh : Attains prior (W θ) (d/2) ξ) :
      Fixed prior (W θ) (d/2) ξ := (Selection.fixed_iff H.bound H.one ht.le).mpr hh.1
  rcases le_or_gt (2*(d/2)*θ^2) 1 with hm|hm
  · exact (fixed_trivial ha ht hm (ht' _ hν)).trans (fixed_trivial ha ht hm (ht' _ hμ.1)).symm
  have hp := above_positive mss (information_formula h) (d:=d) (by
    rw [ks,inv_lt_iff_one_lt_mul₀ (sq_pos_of_ne_zero h.contrast)]; linarith)
  rw [freeEnergy,binary_table] at hp
  have hn (ξ : Trial Bool) (hh : Attains prior (W θ) (d/2) ξ) : ξ ≠ pureLaw prior := by
    rintro rfl
    have hz := hh.2
    rw [pure_value] at hz
    exact (ne_of_lt hp) hz
  exact yp ν μ ((broadcast_iff ha.2.le hd.le).mp (ht' _ hν))
    ((broadcast_iff ha.2.le hd.le).mp (ht' _ hμ.1)) (hn _ hν) (hn _ hμ.1)

theorem binary_regular (h : Parameters Bool θ)
    (mss : MosselSlySohn Bool θ) (ks : mssThreshold Bool θ = (θ^2)⁻¹)
    (yp : ∀ d, 0 < d → YuPolyanskiy d ((1-θ)/2)) (t : ℝ) (ht : 0 < t) :
    DifferentiableAt ℝ (fun s => s * truth prior (W θ) - profile prior (W θ) s) t := by
  have hh := binary_unique h (d:=2*t) (by positivity) mss ks (yp _ (by positivity))
  rw [mul_div_cancel_left₀ _ (by norm_num)] at hh
  have hw := (Edges.symmetric_eq Bool θ).symm.trans (binary_table θ)
  have he := ((Edges.simple_uniqueness Bool θ h.size h.lo h.hi h.contrast).1 t ht).2
  rw [hw] at he
  exact he.mpr hh
end Sparse.SBM
