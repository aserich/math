import Sockets.Robust
open Selection Sockets Finset Filter Topology
noncomputable section
namespace Codes.Compare
variable {S Q : Type} [Fintype S] [Fintype Q] {k : ℕ} {a b ε : ℝ}
    {M : Model S Q k} {U : Rate S} {W : Rate (Config Q k)}
    {K : Rate (Config Q k)} 

theorem slice_compare (h : Finer W K) (u : Fin k → Selection.Dist Q) (i : Fin k) :
    Finer (testAt W u i) (testAt K u i) := by
  intro f hf
  apply h (fun w => f (slice w u i))
  refine ⟨hf.ct.comp (testAt_ct u i),convex_Ici _,?_⟩
  intro x hx y hy a b ha hb he
  have hn (z : Config Q k → ℝ) (hz : 0 ≤ z) : 0 ≤ slice z u i := by
    intro q
    rw [slice,multi_eq]
    exact ((Selection.Dist.const _ 0).symm.le.trans (Selection.Dist.mono _ hz))
  have hs : slice (a • x + b • y) u i = a • slice x u i + b • slice y u i := by
    funext j
    simp only [slice,multi_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change (joint _).E (fun t => a*x t + b*y t) = _
    rw [Selection.Dist.add,Selection.Dist.left,Selection.Dist.left]
  dsimp only
  rw [hs]
  exact hf.cv.2 (hn x hx) (hn y hy) ha hb he

theorem sent_stage (M : Model S Q k) (μ : Fin k → Trial Q) (i : Fin k) :
    sent M (stage Q k 1) μ i = message M.factor μ i := by
  simp [sent,stage]

theorem update_order (l : Sound M a) (r : Chan U b) (s : Chan W b)
    (hu : Finer U M.localObs) (hw : Finer W M.factor) (μ : Fin k → Trial Q) :
    Ordered (B (modify M U W) (stage Q k 1) μ) (B M (stage Q k 1) μ) := by
  let t := stage Q k 1
  let N := modify M U W
  have hN := l.modify r s
  have hl := l.receive_chan (stage_allowed Q k l.ge ⟨zero_le_one,le_rfl⟩) μ
  have hr := hN.receive_chan (stage_allowed Q k r.ge ⟨zero_le_one,le_rfl⟩) μ
  have hh (i : Fin k) : Finer (sent N t μ i) (sent M t μ i) := by
    unfold t
    rw [sent_stage,sent_stage]
    exact pool_mono (inputs_mean μ) (testAt_var s.toRegular i) (testAt_var l.fac.toRegular i)
      (fun u => slice_compare hw u i)
  have ho : ∀ i, Finer (receive N t μ i) (receive M t μ i) := deliver_order M.routing M.port hh
  apply transpose_mono M.routing (slotPrior M)
  intro j
  apply project_mono M.prior (M.port j)
  have h1 := omit_chan r.ge hr j
  have h2 := omit_chan l.ge hl j
  have h3 := stack_chan r.ge h1
  have h4 := stack_chan l.ge h2
  exact compare_out (r.both h3) (l.loc.both h4)
    (compare_both r l.loc h3 h4 hu (stack_order r.ge l.ge h1 h2 (omit_order ho j))) M.prior
end Codes.Compare
