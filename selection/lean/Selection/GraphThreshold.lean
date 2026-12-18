module
public import Selection.GraphRecovery
public import Optimizers.Statement

/-! The external input is a proposition about a specified Bernoulli channel,
with the class-normalized limsup definition of its critical degree. It makes
no assertion about Bethe functions, full-sequence success, or the critical size. -/
@[expose] public section
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.SBM
open Edges

/-- Precisely the clauses of Mossel–Sly–Sohn Theorem 1.1 used here, in the
coordinates checked by mss_parameters. The statement at d=0 is proved separately. -/
def MosselSlySohn (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d →
    (d < mssThreshold Q θ →
      Contiguous (graphLaw Q θ d) (nullLaw d) ∧
      Tendsto (fun n => information Q θ d n / (n:ℝ)) atTop (𝓝 (d/2*oneEdge Q θ))) ∧
    (mssThreshold Q θ < d →
      liminf (fun n => information Q θ d n / (n:ℝ)) atTop < d/2*oneEdge Q θ)

def freeEnergy (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ d : ℝ) :=
  Optimizers.profile (Dist.uniform Q) (table (symmetric Q θ)) (d/2)

def positiveFixed (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ d : ℝ) :=
  ∃ μ : Trial Q, Statement.fixed (Dist.uniform Q) (table (symmetric Q θ)) (d/2) μ ∧
    0 < Statement.J (Dist.uniform Q) (table (symmetric Q θ)) (d/2) μ

def critical (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ : ℝ) :=
  sInf {d : ℝ | 0 < d ∧ positiveFixed Q θ d}

variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {θ d : ℝ}

theorem positive_iff (h : Parameters Q θ) (hd : 0 ≤ d) :
    0 < freeEnergy Q θ d ↔ positiveFixed Q θ d := by
  obtain ⟨μ,hf,hb,hl⟩ := Statement.selection (Dist.uniform Q) (table (symmetric Q θ)) (d/2)
    (fun z => (weight_pos h (z 0) (z 1)).le) (by positivity)
  have he : freeEnergy Q θ d = Statement.J (Dist.uniform Q) (table (symmetric Q θ)) (d/2) μ :=
    hl.limUnder_eq
  rw [he]
  refine ⟨fun hp => ⟨μ,hf,hp⟩,?_⟩
  rintro ⟨ν,hν,hp⟩
  exact hp.trans_le (hb ν hν)

theorem divergence_of_information (h : Parameters Q θ) (hd : 0 < d)
    (hi : Tendsto (fun n => information Q θ d n / (n:ℝ)) atTop
      (𝓝 (d/2*oneEdge Q θ - freeEnergy Q θ d))) :
    Tendsto (fun n => kl (graphLaw Q θ d n) (nullLaw d n) / (n:ℝ)) atTop
      (𝓝 (freeEnergy Q θ d)) := by
  simpa only [add_div,add_sub_cancel_right,sub_sub_cancel] using
    (conditional_limit h hd).sub hi

def InformationFormula (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ : ℝ) :=
  ∀ d : ℝ, 0 < d → Tendsto (fun n => information Q θ d n / (n:ℝ)) atTop
    (𝓝 (d/2*oneEdge Q θ - freeEnergy Q θ d))

theorem mss_nonneg (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (θ : ℝ) :
    0 ≤ mssThreshold Q θ := Real.sInf_nonneg fun _ ha => ha.1.le

theorem above_positive (external : MosselSlySohn Q θ) (hi : InformationFormula Q θ)
    (hu : mssThreshold Q θ < d) : 0 < freeEnergy Q θ d := by
  have hd := (mss_nonneg Q θ).trans_lt hu
  have hh := (external d hd).2 hu
  rw [(hi d hd).liminf_eq] at hh
  linarith

theorem identify (h : Parameters Q θ) (external : MosselSlySohn Q θ)
    (hi : InformationFormula Q θ) : critical Q θ = mssThreshold Q θ := by
  let S := {r : ℝ | 0 < r ∧ positiveFixed Q θ r}
  have above (r) (hr : mssThreshold Q θ < r) : r ∈ S := by
    have hr' := (mss_nonneg Q θ).trans_lt hr
    exact ⟨hr',(positive_iff h hr'.le).mp (above_positive external hi hr)⟩
  change sInf S = _
  apply le_antisymm
  · exact le_of_forall_pos_le_add fun ε hε =>
      csInf_le ⟨0,fun _ hz => hz.1.le⟩ (above _ (lt_add_of_pos_right _ hε))
  refine le_csInf ⟨_,above _ (lt_add_of_pos_right _ zero_lt_one)⟩ ?_
  rintro r ⟨hr,hp⟩
  by_contra! hlt
  have he := tendsto_nhds_unique (hi r hr) (((external r hr).1 hlt).2)
  have hh := (positive_iff h hr.le).mpr hp
  linarith

/-- No conclusion at equality. -/
theorem threshold_of_information (h : Parameters Q θ) (external : MosselSlySohn Q θ)
    (hi : InformationFormula Q θ) :
    critical Q θ = mssThreshold Q θ ∧
    (∀ d, 0 ≤ d → d < critical Q θ → NoRecovery Q θ d ∧
       Contiguous (graphLaw Q θ d) (nullLaw d) ∧ ¬ Detection (graphLaw Q θ d) (nullLaw d)) ∧
    (∀ d, critical Q θ < d → Recovery Q θ d ∧ Detection (graphLaw Q θ d) (nullLaw d)) := by
  have he := identify h external hi
  rw [he]
  refine ⟨rfl,?_,?_⟩
  · intro d hd hu
    have hh : NoRecovery Q θ d ∧ Contiguous (graphLaw Q θ d) (nullLaw d) := by
      rcases hd.eq_or_lt with rfl|hp
      · exact zero_degree Q θ
      exact ⟨below_recovery hp hu,((external d hp).1 hu).1⟩
    exact ⟨hh.1,hh.2,hh.2.no_test⟩
  intro d hu
  have hd := (mss_nonneg Q θ).trans_lt hu
  have hc := above_positive external hi hu
  have hl := divergence_of_information h hd (hi d hd)
  exact ⟨graph_recovery h hd hc hl,graph_detection h hd hc hl⟩

