module
public import Bethe.PortView

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


abbrev Flow (c W : ℝ) := State c W → ℕ → ℝ≥0∞
def avg (f : Flow c W) (a : Net c W) (i j : ℕ) :=
  ∫⁻ z, f (a.seen z i) (a.rank z i j) ∂colors
def draw (r : Root c W × Hue) := r.1.1.seen r.2 r.1.2

theorem mdraw : Measurable (draw (c:=c) (W:=W)) :=
  meas_select (f:=fun (r : Root c W × Hue) i => r.1.1.seen r.2 i)
    (fun i => (mseen i).comp (measurable_fst.fst.prodMk measurable_snd)) measurable_fst.snd

variable {f : Flow c W} (hf : ∀ i, Measurable fun v => f v i)
include hf

theorem mread (i j : ℕ) :
    Measurable fun v : Net c W × Hue => f (v.1.seen v.2 i) (v.1.rank v.2 i j) :=
  meas_select (f:=fun (v : Net c W × Hue) p => f (v.1.seen v.2 i) p) (fun p => (hf p).comp (mseen i)) (mrank i j)

theorem mavg (i j : ℕ) : Measurable fun a => avg f a i j := (mread hf i j).lintegral_prod_right'

/-- Integrating out the labels turns an arbitrary port-dependent test
into a legal isomorphism-invariant transport on the original law. -/
theorem avg_invariant (E : Iso a b) (hi : i ∈ E.dom) (hj : j ∈ a.near i) :
    avg f a i j = avg f b (E.e i) (E.e j) := by
  have hm (r : Net c W) (s t : ℕ) :
      Measurable fun z => f (r.seen z s) (r.rank z s t) :=
    (mread hf s t).comp (measurable_const.prodMk measurable_id)
  unfold avg
  rw [← (thin E.left_inj).lintegral_comp (hm a i j),
    ← (thin Iso.right_inj).lintegral_comp (hm b (E.e i) (E.e j))]
  apply lintegral_congr_ae
  filter_upwards [sample_inj] with z hz
  have he := hz.comp E.left_inj
  have hd := hz.comp Iso.right_inj
  exact congrArg₂ f (E.equal he hd (E.couple z) hi)
    (E.ranks he hd (E.couple z) hi (E.closed _ hi _ hj))

namespace Law

variable (L : Law c W)

def states (L : Law c W) := (L.μ.prod colors).map draw

omit hf in
theorem sample : MeasurePreserving draw (L.μ.prod colors) L.states := ⟨mdraw,rfl⟩

omit hf in
instance : IsProbabilityMeasure L.states := ⟨by
  rw [states,Measure.map_apply mdraw MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem outgoing : (∫⁻ v, ∑ p ∈ v.links, f v p ∂L.states) =
    ∫⁻ r, ∑ j ∈ r.1.near r.2, avg f r.1 r.2 j ∂L.μ := by
  have hm := meas_sum State.mlinks hf
  rw [← L.sample.lintegral_comp hm]
  refine Eq.trans (lintegral_prod _ (hm.comp mdraw).aemeasurable) ?_
  refine lintegral_congr fun r => ?_
  unfold avg
  rw [← lintegral_finsetSum _ (f:=fun j z => f (r.1.seen z r.2) (r.1.rank z r.2 j))
    (fun j _ => (mread hf _ j).comp (measurable_const.prodMk measurable_id))]
  refine lintegral_congr fun z => ?_
  exact sum_image (f:=f (r.1.seen z r.2)) (r.1.rank_inj z r.2)

theorem balance : (∫⁻ v, ∑ p ∈ v.links, f v p ∂L.states) =
    ∫⁻ v, ∑ p ∈ v.links, f (v.shift p) (v.undo p) ∂L.states := by
  let g : Flow c W := fun v p => f (v.shift p) (v.undo p)
  have hg (p : ℕ) : Measurable fun v => g v p :=
    meas_select (f:=fun (v : State c W) i => f (v.shift p) i) (fun i => (hf i).comp (State.mshift p))
      (State.mundo p)
  rw [L.outgoing hf,L.outgoing hg,L.adjacent (avg f) (mavg hf) (fun E _ h _ h' =>
    avg_invariant hf E h h')]
  refine lintegral_congr fun r => sum_congr rfl fun j hj => lintegral_congr fun z => ?_
  unfold g
  rw [State.step_to z hj,show (r.1.seen z r.2).undo (r.1.rank z r.2 j) =
    r.1.rank z j r.2 from back_rank z hj]

end Law
end
end Bethe.Net
