module
public import Bethe.RawTestMass

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


open Tree.Ball
variable {μ : Measure (Root c W)} [IsProbabilityMeasure μ] {A : Finset ℝ}

/-- Collect the countably many functions whose atom sets we must
avoid. Use the existing countable-list lemma on an edgeless space,
storing the functions in the unused weight coordinates. This step
does not use mass transport of the proposed limiting measure. -/
def entry (a : Net c W) (i : ℕ) : ℕ → ℝ
  | 0 => a.b i
  | j+1 => a.w i j

def catalogue (μ : Measure (Root c W)) [IsProbabilityMeasure μ] : Tree where
  V := Root c W
  μ := μ
  ports _ := ∅
  move v _ := v
  back _ i := i
  b _ := 0
  w v n := v.1.entry (Nat.unpair n).1 (Nat.unpair n).2
  mp := measurable_const
  mm _ := measurable_id
  mr _ := measurable_const
  mb := measurable_const
  mw n := by
    cases (Nat.unpair n).2 with
    | zero => exact (mb _).comp measurable_fst
    | succ j => exact (mw _ j).comp measurable_fst
  hb _ := le_rfl
  hw v n := by
    cases (Nat.unpair n).2 with
    | zero => exact (v.1.hb _).1
    | succ j => exact (v.1.hw _ j).1
  incidence := by simp
  reverse := by simp
  twice := by simp
  same := by simp
  balance := by simp

theorem clear_entries (hA : ∀ t ∈ A, t ∉ singular (catalogue μ)) :
    ∀ᵐ r ∂μ, ∀ i j, 0 < margin A (r.1.entry i j) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have h := margin_pos hA (fun v => (catalogue μ).w v (Nat.pair i j))
    (fun t ht => Or.inr (Set.mem_iUnion.mpr ⟨_,ht⟩))
  simp only [catalogue,Nat.unpair_pair] at h
  exact h

theorem clear_ball (L : Law c W) (hA : ∀ t ∈ A, t ∉ singular (catalogue μ)) (r : ℕ) :
    ∀ᵐ v ∂μ, 0 < space A L.tree r (point v) := by
  filter_upwards [clear_entries hA] with v hv
  suffices ∀ i, 0 < space A L.tree r (v.1.seen 0 i) from this _
  intro i
  induction r generalizing i with
  | zero => exact hv _ 0
  | succ r ih =>
    erw [space]
    apply (lt_fold_min _).mpr
    refine ⟨ih i,fun p hp => ?_⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (show p ∈ v.1.ports 0 i from hp)
    have hm : L.tree.move (v.1.seen 0 i) (v.1.rank 0 i j) = v.1.seen 0 j := State.step_to _ hj
    have hw : L.tree.w (v.1.seen 0 i) (v.1.rank 0 i j) = v.1.w i j := weight_rank _ hj
    erw [hm,hw]
    exact lt_min (hv _ (j+1)) (ih j)

def smoothAvg (L : Law c W) (μ : Measure (Root c W)) (A : Finset ℝ) (r : ℕ)
    (f : ℕ → ℝ) (n : ℕ) := ∫ v, Tree.Ball.smooth A r n f L.tree (point v) ∂μ

theorem clear_limit (L : Law c W) (hA : ∀ t ∈ A, t ∉ singular (catalogue μ))
    (r : ℕ) {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    Tendsto (smoothAvg L μ A r f) atTop (𝓝 (∫ v, f (v.1.code (thresholds A) r v.2) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n v => Tree.Ball.smooth A r n f L.tree (point v)) (fun _ => 1)
    (fun n => (((smooth_test A r n hf).meas L.tree).comp mpoint).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun v => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact (smooth_test A r n hf).bound _ _
  filter_upwards [clear_ball L hA r] with v hv
  obtain ⟨k,hk⟩ := exists_nat_gt (1/space A L.tree r (point v))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hp := (div_lt_iff₀ hv).mp (hk.trans_le (Nat.cast_le.mpr hn))
  simp only [Tree.Ball.smooth,Tree.Ball.cutoff,min_eq_left hp.le,one_mul]
  exact congrArg f (L.code_eq _ _ _ _ _)

end
end Bethe.Net
