module
public import Bethe.RawIsomorphism

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


namespace Pair

variable {μ : Measure (Root c W)} {d n m : ℕ}

def rev (z : Pair c W) : Pair c W := ((z.1.1,z.2),z.1.2)
theorem mrev : Measurable (rev (c:=c) (W:=W)) :=
  (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
@[simp] theorem rev_rev (z : Pair c W) : z.rev.rev = z := rfl
def valid (z : Pair c W) := z.2 ∈ z.1.1.near z.1.2
def small (d : ℕ) (z : Pair c W) :=
  (z.1.1.near z.1.2).card ≤ d ∧ (z.1.1.near z.2).card ≤ d
def selected (d : ℕ) : Set (Pair c W) := {e | e.valid ∧ small d e}

def edgeMeasure (μ : Measure (Root c W)) (d : ℕ) : Measure (Pair c W) :=
  (μ.prod Measure.count).restrict (selected d)

theorem mrow : Measurable fun v : Root c W => v.1.near v.2 :=
  meas_select (f:=fun (v : Root c W) i => v.1.near i)
    (fun i => (mnear i).comp measurable_fst) measurable_snd

theorem mvalid : MeasurableSet {z : Pair c W | z.valid} :=
  (show MeasurableSet {p : Finset ℕ × ℕ | p.2 ∈ p.1} from .of_discrete).preimage
    ((mrow.comp measurable_fst).prodMk measurable_snd)

theorem msmall (d : ℕ) : MeasurableSet {z : Pair c W | small d z} :=
  (measurableSet_le (meas_discrete Finset.card (mrow.comp measurable_fst)) measurable_const).inter
    (measurableSet_le (meas_discrete Finset.card (mrow.comp mrev.fst)) measurable_const)

theorem mselected (d : ℕ) : MeasurableSet (selected (c:=c) (W:=W) d) :=
  mvalid.inter (msmall d)

theorem valid_rev {z : Pair c W} (h : z.valid) : z.rev.valid := z.1.1.sym _ _ h

theorem selected_ae (μ : Measure (Root c W)) (d : ℕ) :
    ∀ᵐ z ∂edgeMeasure μ d, z.valid := (ae_restrict_mem (mselected d)).mono fun _ hz => hz.1

theorem int_edges [IsProbabilityMeasure μ] {g : Pair c W → ℝ≥0∞}
    (d : ℕ) (hg : Measurable g) :
    (∫⁻ e, g e ∂edgeMeasure μ d) =
      ∫⁻ v, ∑ j ∈ v.1.near v.2, if small d (v,j) then g (v,j) else 0 ∂μ := by
  rw [edgeMeasure,← lintegral_indicator (mselected d),
    lintegral_prod _ (hg.indicator (mselected d)).aemeasurable]
  refine lintegral_congr fun v => ?_
  rw [lintegral_count,tsum_eq_sum (s:=v.1.near v.2) (fun j hj =>
    Set.indicator_of_notMem (show (v,j) ∉ selected d from fun h => hj h.1) g)]
  refine sum_congr rfl fun j hj => ?_
  simp only [Set.indicator,selected,Set.mem_ofPred,valid,hj,true_and]

instance finite [IsProbabilityMeasure μ] : IsFiniteMeasure (edgeMeasure μ d) := by
  constructor
  rw [← lintegral_one,int_edges d measurable_const]
  refine lt_of_le_of_lt (b:=(∫⁻ _ : Root c W, (d:ℝ≥0∞) ∂μ)) (lintegral_mono fun v => ?_) (by simp)
  by_cases h : (v.1.near v.2).card ≤ d
  · refine (sum_le_sum (g:=fun _ => (1:ℝ≥0∞)) (fun _ _ => ?_)).trans ?_
    · split <;> simp
    · simpa using h
  simp [small,h]

def cost (f : Cost c W) (s : Pair c W) := f s.1.1 s.1.2 s.2

theorem mcost {f : Cost c W} (h : MeasCost f) : Measurable (cost f) :=
  meas_select (f:=fun (r : Pair c W) j => f r.1.1 r.1.2 j)
    (fun j => meas_select (f:=fun (r : Pair c W) i => f r.1.1 i j)
      (fun i => (h i j).comp measurable_fst.fst) measurable_fst.snd) measurable_snd

end Pair
end
end Bethe.Net
