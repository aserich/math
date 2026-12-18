import Selection.GraphThreshold
import BernUnique

/-! Corollary 3. The only external input is the stated theorem about the
symmetric Bernoulli block model, not an axiom in the environment. -/
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.SBM
open Edges
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {θ d : ℝ} {n : ℕ}

set_option maxHeartbeats 1400000 in
theorem finite_information (h : Parameters Q θ) (hd : 0 < d) (hn : Large Q θ d n) :
    information Q θ d n =
      simpleInfo (Dist.uniform Q) (scaled (symmetric Q θ) (d/2)) n := by
  let p := labels Q n
  let A := scaled (symmetric Q θ) (d/2)
  change entropy p - uncertainty p (channel Q θ d n) =
    entropy p - bern p p (fun e => (n:ℝ)⁻¹ • edge A e)
  unfold uncertainty bern
  apply congrArg (entropy p - ·)
  refine sum_congr rfl fun y _ => ?_
  apply congrArg (weighted p entropy)
  funext x
  apply congrArg (p x * ·)
  change (∏ i, coin (probEdge θ d x i) (y i)) = _
  refine prod_congr rfl fun i _ => ?_
  have he : probEdge θ d x i = ((n:ℝ)⁻¹ • edge A i) x := by
    simp only [probEdge,A,edge,scaled,Pi.smul_apply,smul_eq_mul]
    ring
  rw [coin_apply (Set.Ioo_subset_Icc_self (hn.interior h hd x i)),he]

theorem information_formula (h : Parameters Q θ) : InformationFormula Q θ := by
  intro d hd
  have hh := simple_profile (Dist.uniform Q) (symmetric Q θ)
    (fun i j => by simp [symmetric,eq_comm]) (weight_pos h) (t:=d/2) (by positivity)
  have he : truth (Dist.uniform Q) (table (symmetric Q θ)) = oneEdge Q θ :=
    phi_mean θ (0 : Fin 2) 1 (by decide)
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards [large_eventually Q θ d] with n hn
  rw [finite_information h hd hn]

/-- Unconditional. This is the divergence of the Bernoulli graph law itself
relative to the Erdős–Rényi null, in nats per vertex. -/
theorem divergence_limit (h : Parameters Q θ) (hd : 0 < d) :
    Tendsto (fun n => kl (graphLaw Q θ d n) (nullLaw d n) / (n:ℝ)) atTop
      (𝓝 (freeEnergy Q θ d)) :=
  divergence_of_information h hd (information_formula h d hd)

/-- Full-sequence implications of a positive fixed-point value do not use
Mossel–Sly–Sohn. -/
theorem success (h : Parameters Q θ) (hd : 0 < d) (hp : positiveFixed Q θ d) :
    Recovery Q θ d ∧ Detection (graphLaw Q θ d) (nullLaw d) := by
  have hc := (positive_iff h hd.le).mpr hp
  have hl := divergence_limit h hd
  exact ⟨graph_recovery h hd hc hl,graph_detection h hd hc hl⟩

/-- Selection, Corollary 3. A conditional theorem with precisely the external
input of Section 9.3 as a proposition argument. -/
theorem threshold (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ : ℝ)
    (hq : 2 ≤ Fintype.card Q) (hl : -1 / ((Fintype.card Q:ℝ)-1) < θ)
    (hu : θ < 1) (hz : θ ≠ 0) (external : MosselSlySohn Q θ) :
    critical Q θ = mssThreshold Q θ ∧
    (∀ d, 0 ≤ d → d < critical Q θ → NoRecovery Q θ d ∧
      Contiguous (graphLaw Q θ d) (nullLaw d) ∧ ¬ Detection (graphLaw Q θ d) (nullLaw d)) ∧
    (∀ d, critical Q θ < d → Recovery Q θ d ∧ Detection (graphLaw Q θ d) (nullLaw d)) := by
  have h : Parameters Q θ := ⟨hq,hl,hu,hz⟩
  exact threshold_of_information h external (information_formula h)
end Sparse.SBM

