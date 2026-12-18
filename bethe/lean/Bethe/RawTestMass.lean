module
public import Bethe.RawTests

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


namespace Lens
variable (D : Lens W) (n d : ℕ) (A : Set ℕ) (dir : Bool) (L : Law c W)

def event : Set (Pair c W) :=
  {z | D.signature (if dir then Pair.rev z else z) n ∈ A}

theorem mevent : MeasurableSet (D.event (c:=c) n A dir) := by
  have he : Measurable fun z : Pair c W => if dir then Pair.rev z else z := by
    cases dir
    · exact measurable_id
    · exact Pair.mrev
  exact (Set.to_countable A).measurableSet.preimage
    ((measurable_pi_apply n).comp (D.msig.comp he))

theorem seen_degree (a : Net c W) (i : ℕ) :
    L.tree.degree (a.seen 0 i) = (a.near i).card :=
  card_image_of_injOn (a.rank_inj 0 i)

theorem ask_eq (hj : j ∈ a.near i) :
    D.ask n d A dir L.tree (a.seen 0 i) (a.rank 0 i j) =
      if Pair.small d ((a,i),j) ∧ ((a,i),j) ∈ D.event n A dir then (1:ℝ) else 0 := by
  have he : L.tree.move (a.seen 0 i) (a.rank 0 i j) = a.seen 0 j := State.step_to _ hj
  have hw : L.tree.w (a.seen 0 i) (a.rank 0 i j) = a.w i j := weight_rank _ hj
  unfold ask
  erw [he,hw,seen_degree L,seen_degree L,← L.code_eq,← L.code_eq]
  cases dir <;> simp only [Pair.small,event,Set.mem_ofPred,eye,signature,Pair.rev,profile,
    Bool.false_eq_true,ite_true,ite_false,and_assoc,a.flip j i (a.sym i j hj)]

theorem scan_mass (μ : Measure (Root c W)) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (∫ s, D.scan n d A dir L.tree (point s) ∂μ) =
      Pair.edgeMeasure μ d (D.event n A dir) := by
  have hm : Measurable (fun s : Root c W => D.scan n d A dir L.tree (point s)) :=
    (L.tree.mstar (D.mask n d A dir L.tree)).comp mpoint
  have hp (s : Root c W) (p : ℕ) : 0 ≤ D.ask n d A dir L.tree (point s) p := by
    unfold ask;split <;> simp
  have hi := int_bound (μ:=μ) hm (fun s => D.scan_bound n d A dir L.tree (point s))
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s =>
    sum_nonneg (fun p _ => hp s p)),← lintegral_indicator_one (D.mevent n A dir),
    Pair.int_edges (g:=(D.event (c:=c) n A dir).indicator 1) d
      (measurable_const.indicator (D.mevent n A dir))]
  refine lintegral_congr fun s => ?_
  unfold scan Tree.star
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => hp s p)]
  change (∑ p ∈ (s.1.near s.2).image (s.1.rank 0 s.2),
    ENNReal.ofReal (D.ask n d A dir L.tree (s.1.seen 0 s.2) p)) = _
  rw [sum_image (s.1.rank_inj 0 s.2)]
  refine sum_congr rfl fun j hj => ?_
  erw [D.ask_eq n d A dir L hj]
  simp only [Set.indicator,Pi.one_apply]
  split_ifs <;> simp_all only [ENNReal.ofReal_one,ENNReal.ofReal_zero] <;> tauto

variable {μ : Measure (Root c W)} [IsProbabilityMeasure μ] {U : ℕ → Tree}

theorem balanced (L : Law c W) (h : ∀ n, reads μ U (D.P n)) : D.Balanced μ := by
  intro d n A
  have hh := D.scan_limit n d A false L (h n)
  have he := tendsto_nhds_unique
    (hh.congr' (Eventually.of_forall fun i => D.scan_int n d A (U i)))
    (D.scan_limit n d A true L (h n))
  exact (D.scan_mass n d A false L μ).symm.trans
    ((congrArg ENNReal.ofReal he).trans (D.scan_mass n d A true L μ))

end Lens
end
end Bethe.Net
