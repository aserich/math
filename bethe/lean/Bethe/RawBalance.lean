module
public import Bethe.RawCylinders

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


variable {D : Lens W} {μ : Measure (Root c W)} [IsProbabilityMeasure μ]

namespace Pair

theorem limit_edges (μ : Measure (Root c W)) [IsProbabilityMeasure μ]
    {g : Pair c W → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ v, ∑ j ∈ v.1.near v.2, g (v,j) ∂μ) =
      ⨆ d, ∫⁻ e, g e ∂edgeMeasure μ d := by
  let F (d : ℕ) (v : Root c W) :=
    ∑ j ∈ v.1.near v.2, if small d (v,j) then g (v,j) else 0
  have hm (d : ℕ) : Measurable (F d) :=
    meas_sum mrow fun j => Measurable.ite
      ((msmall d).preimage (measurable_id.prodMk measurable_const))
      (hg.comp (measurable_id.prodMk measurable_const)) measurable_const
  have he : Monotone F := by
    intro m n h v
    refine sum_le_sum fun j _ => ?_
    by_cases hj : small m (v,j)
    · have hk : small n (v,j) := ⟨hj.1.trans h,hj.2.trans h⟩
      rw [ite_eq_left hj,ite_eq_left hk]
    rw [ite_eq_right hj];exact bot_le
  simp_rw [int_edges _ hg]
  refine Eq.trans ?_ (lintegral_iSup (μ:=μ) hm he)
  refine lintegral_congr fun v => le_antisymm ?_ (iSup_le fun n => ?_)
  · let d := max (v.1.near v.2).card ((v.1.near v.2).sup (fun j => (v.1.near j).card))
    refine le_trans (b:=F d v) ?_ (le_iSup (fun n => F n v) d)
    refine sum_le_sum fun j hj => ?_
    rw [ite_eq_left (show small d (v,j) from
      ⟨le_max_left _ _,(le_sup (f:=fun j => (v.1.near j).card) hj).trans (le_max_right _ _)⟩)]
  exact sum_le_sum fun _ _ => by split <;> simp

end Pair

def erase (hc : 0 < c) (r : Root c W) : Root c W := (plain hc r.1,r.2)

theorem merase (hc : 0 < c) : Measurable (erase (W:=W) hc) :=
  ((mplain hc).comp measurable_fst).prodMk measurable_snd

theorem Lens.Balanced.reversible (hc : 0 < c) (h : D.Balanced μ) :
    Reversible (μ.map (erase hc)) := by
  intro f hm he
  let g : Pair c W → ℝ≥0∞ := Pair.cost (fun a => f (plain hc a))
  have hg : Measurable g := Pair.mcost (fun i j => (hm i j).comp (mplain hc))
  have hh : Measurable (Pair.cost f) := Pair.mcost hm
  have h₁ : Measurable fun v : Root c W => ∑ j ∈ v.1.near v.2, f v.1 v.2 j :=
    meas_sum Pair.mrow fun j => hh.comp (measurable_id.prodMk measurable_const)
  have h₂ : Measurable fun v : Root c W => ∑ j ∈ v.1.near v.2, f v.1 j v.2 :=
    meas_sum Pair.mrow fun j => (hh.comp Pair.mrev).comp (measurable_id.prodMk measurable_const)
  rw [lintegral_map h₁ (merase hc),lintegral_map h₂ (merase hc)]
  refine (Pair.limit_edges μ hg).trans
    (Eq.trans ?_ (Pair.limit_edges μ (hg.comp Pair.mrev)).symm)
  refine iSup_congr fun d => ?_
  have h₃ : (Pair.edgeMeasure μ d).map g = (Pair.edgeMeasure μ d).map (g ∘ Pair.rev) :=
    h.cost_map hc hm he d
  exact (lintegral_map (μ:=Pair.edgeMeasure μ d) measurable_id hg).symm.trans
    (by rw [h₃,lintegral_map measurable_id (hg.comp Pair.mrev)];rfl)

def Lens.Balanced.law (hc : 0 < c) (h : D.Balanced μ) : Law c W :=
  have : IsProbabilityMeasure (μ.map (erase hc)) :=
    ⟨by rw [Measure.map_apply (merase hc) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  (h.reversible hc).law

end
end Bethe.Net
