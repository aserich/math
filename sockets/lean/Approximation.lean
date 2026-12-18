import CompareValue
import Gain
open Selection Sockets Finset Filter Topology
noncomputable section
namespace Codes.Compare
variable {S Q : Type} [Fintype S] [Fintype Q] {k : ℕ} {a b ε : ℝ}
    {M : Model S Q k} {U : Rate S} {W : Rate (Config Q k)}
    {K : Rate (Config Q k)} 

def Approximable (L : Rate S) (b : ℝ) :=
  Chan L b ∧ ∀ ε : ℝ, 0 < ε → ∃ D, Block D b ∧ Finer D L ∧ GainClose D L ε

theorem output {Y : Type} [MeasurableSpace Y] [Nonempty S] (L : S → MeasureTheory.Measure Y)
    [∀ x, MeasureTheory.IsProbabilityMeasure (L x)] :
    Approximable (Codes.Channel.full L) (Fintype.card S) := by
  classical
  refine ⟨Codes.Channel.full_chan L,fun δ hδ => ?_⟩
  obtain ⟨n,hn⟩ := (Codes.Channel.gain_close L hδ).exists
  exact ⟨_,Codes.Channel.finite_block L n,Codes.Channel.coarser L n,hn⟩

theorem widen (h : Approximable U a) (hab : a ≤ b) : Approximable U b := by
  refine ⟨h.1.grow hab, fun δ hδ => ?_⟩
  obtain ⟨D,r,s,t⟩ := h.2 δ hδ
  exact ⟨D,r.wider hab,s,t⟩

theorem known_close {V : Rate S} (p : Selection.Dist S) (h : GainClose U V ε) :
    |known p U - known p V| ≤ ε := by
  rw [known_atoms,known_atoms,← Selection.Dist.sub]
  exact p.abs_bound fun i => h _

theorem entropy_close {V : Rate S} (l : Chan U a) (r : Chan V b)
    (p : Selection.Dist S) (h : GainClose U V ε) :
    |remaining p U - remaining p V| ≤ 2*ε := by
  rw [l.site_entropy,r.site_entropy,abs_le]
  have h1 := abs_le.mp (known_close p h)
  have h2 := abs_le.mp (h p)
  constructor <;> linarith

variable {Y : Type} [DecidableEq Y] {tag : Fin k → Y}

def residual (M : Model S Q k) (tag : Fin k → Y) (n : ℕ) :=
  ((wireLaw n tag).E fun e => remaining (iid M.prior n) (network M (full Q k n) e)) / n

omit [DecidableEq Y] [Fintype Q] in
theorem net_chan (l : Sound M a) {n : ℕ} (e : Design n tag) :
    Chan (network M (full Q k n) e) (a^n * a^n) :=
  (stack_chan l.ge (fun i : Fin n => l.loc.lift_map (fun x : Config S n => x i))).both
    (stack_chan l.ge (fun i => l.fac.lift_map (readRow M e i)))

omit [DecidableEq Y] in
theorem residual_close (l : Sound M a) (r : Chan U b) (s : Chan W b)
    (hu : GainClose U M.localObs ε) (hw : GainClose W M.factor ε)
    (tag : Fin k → Y) {n : ℕ} (hn : 0 < n) :
    |residual (modify M U W) tag n - residual M tag n| ≤ 4*ε := by
  rw [residual,residual,← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)),
    div_le_iff₀ (by positivity),← Selection.Dist.sub]
  apply Selection.Dist.abs_bound
  intro e
  exact (entropy_close (net_chan (l.modify r s) e) (net_chan l e)
    (iid M.prior n) (node_change hu hw l r s e)).trans_eq (by ring)

def expense (M : Model S Q k) :=
  known M.prior M.localObs + known (joint (slotPrior M)) M.factor

theorem cost_close (hu : GainClose U M.localObs ε) (hw : GainClose W M.factor ε) :
    |expense (modify M U W) - expense M| ≤ 2*ε := by
  have hl := abs_le.mp (known_close M.prior hu)
  have hr := abs_le.mp (known_close (joint (slotPrior M)) hw)
  change |known M.prior U + known (joint (slotPrior M)) W -
    (known M.prior M.localObs + known (joint (slotPrior M)) M.factor)| ≤ _
  rw [abs_le]
  constructor <;> linarith

variable [Nonempty Q] [Nonempty S]
theorem finite_residual {c : ℝ} (l : Ready M tag b) (h : Maximum M (stage Q k 1) c) :
    Tendsto (residual M tag) atTop (𝓝 (entropy M.prior - expense M + c)) := by
  have h0 : expense M = meanCost M := by
    simp only [expense,meanCost,known_atoms,funext (trueCost_atom l.loc.toChan),
      funext (trueCost_atom l.fac.toChan)]
  rw [h0,show entropy M.prior - meanCost M + c = entropy M.prior - (meanCost M - c) by ring]
  apply (tendsto_const_nhds.sub (l.mutualInfo_limit h)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : entropy (iid M.prior n) = n * entropy M.prior := by
    simpa using! entropy_joint (fun _ : Fin n => M.prior)
  have hg (e : Design n tag) :
      remaining (iid M.prior n) (network M (full Q k n) e) =
      entropy (iid M.prior n) - informationGiven (iid M.prior n) (network M (full Q k n) e) := by
    have hc := l.net (legal_full l.ge) e
    unfold remaining
    rw [hc.out_test _ entropy_ct,hc.entropy_identity]
  simp only [residual,hg,he,Selection.Dist.sub,Selection.Dist.const,sub_div,
    mul_div_cancel_left₀ _ (show (n:ℝ) ≠ 0 by positivity),mutualInfo]
end Codes.Compare
