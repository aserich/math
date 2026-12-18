import BernLimit
import Optimizers.Statement
open Selection Real Filter Topology
open Selection.Optimizers (profile)
open Sparse.Counts
noncomputable section
namespace Sparse.Edges
variable {Q : Type} [Fintype Q] (p : Selection.Dist Q)

theorem information_profile {k : ℕ} (W : Config Q k → ℝ)
    (hw : ∀ i, 0 < W i) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => mutualInformation p W t n / n) atTop
      (𝓝 (t * truth p W - profile p W t)) := by
  have h : 0 ≤ W := fun i => (hw i).le
  have hg := (Optimizers.Statement.regular p W hw).1 _ ht
  refine ((known_limit p h t).sub hg).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  rw [(series_bridge p h ht n).2,Statement.conditional_eq p h ht,graph_entropy_eq p h ht]
  have hid : Statement.graph p W t n = density p W t n := by
    unfold Statement.graph Statement.poisson
    simp only [Statement.draws_eq]
    rfl
  rw [hid]
  ring

theorem scaled_info (A : Q → Q → ℝ) (t : ℝ) (n : ℕ) :
    mutualInformation p (table (scaled A t)) (1/2) n = mutualInformation p (table A) t n := by
  have hid : Sparse.Counts.joint p (table (scaled A t)) (1/2) n = Sparse.Counts.joint p (table A) t n := by
    funext y x
    unfold Sparse.Counts.joint massAt law
    congr 3
    funext i
    congr 2
    unfold table scaled
    ring
  unfold mutualInformation conditionalEntropy
  rw [hid]

theorem simple_profile (A : Q → Q → ℝ) (hs : ∀ i j, A i j = A j i)
    (hw : ∀ i j, 0 < A i j) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => simpleInfo p (scaled A t) n / n) atTop
      (𝓝 (t * truth p (table A) - profile p (table A) t)) := by
  have ha (i j) : 0 ≤ scaled A t i j := mul_nonneg (by positivity) (hw _ _).le
  have hh := entropy_transfer p (scaled A t) (fun i j => by simp [scaled,hs i j]) ha
  have h := (information_profile p (table A) (fun z => hw _ _) ht).add hh
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  rw [← scaled_info p A,mutualInformation,sub_div,
    (series_bridge p (W:=table (scaled A t)) (fun _ => ha _ _) (by norm_num : (0:ℝ) ≤ 1/2) n).1,
    simpleInfo,sub_div]
  ring

variable (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q]
omit [Nonempty Q] in
theorem symmetric_eq (θ : ℝ) : table (symmetric Q θ) = Optimizers.table Q 2 θ := by
  funext z
  have h : Optimizers.sameColor z ↔ z 0 = z 1 := by
    refine ⟨fun h => h _ _,fun h i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [h]
  simp [table,symmetric,Optimizers.table,h]

/-- At every positive t the simple-graph per-site information has the
displayed limit. Its differentiability detects precisely the same ties. -/
theorem simple_uniqueness (θ : ℝ) (hq : 2 ≤ Fintype.card Q)
    (hl : -1 / ((Fintype.card Q:ℝ)-1) < θ) (hu : θ < 1) (hz : θ ≠ 0) :
    let p := Dist.uniform Q
    let W := Optimizers.table Q 2 θ
    let I := fun t => t * truth p W - profile p W t
    (∀ t, 0 < t →
      Tendsto (fun n : ℕ => simpleInfo p (scaled (symmetric Q θ) t) n / n) atTop (𝓝 (I t)) ∧
      (DifferentiableAt ℝ I t ↔ ∃! μ, Optimizers.Statement.Maximizes p W t μ)) ∧
    {t | 0 < t ∧ ¬ ∃! μ, Optimizers.Statement.Maximizes p W t μ}.Countable := by
  intro p W I
  have hl' : -1 / ((Fintype.card Q:ℝ)^(2-1:ℕ)-1) < θ := by simpa using hl
  have hh := Optimizers.Statement.uniqueness Q 2 θ hq le_rfl hl' hu hz
  have hp := (Optimizers.admissible hq (k:=2) le_rfl hl' hu).1
  rw [← symmetric_eq] at hp
  have hv (i j : Q) : 0 < symmetric Q θ i j := by
    simpa [table] using hp (fun k => if k = 0 then i else j)
  refine ⟨?_,hh.2⟩
  intro t ht
  constructor
  · have h := simple_profile p _ (fun i j => by simp [symmetric,eq_comm]) hv ht.le
    rw [symmetric_eq] at h
    exact h
  · rw [← hh.1 t ht]
    have dh : DifferentiableAt ℝ (fun s => s * truth p W) t :=
      differentiableAt_id.mul_const _
    refine ⟨fun h => ?_,fun h => dh.sub h⟩
    have e : profile p W = (fun s => s * truth p W) - I := by
      funext s
      simp [I]
    change DifferentiableAt ℝ (profile p W) t
    rw [e]
    exact dh.sub h
end Sparse.Edges
