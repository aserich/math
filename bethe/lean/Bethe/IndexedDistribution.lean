module
public import Bethe.IndexedEvents

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}

variable {u : Tape} {w : Labels.Ω} {hc : 0 < c} {L : Law c W}


theorem Linked.size_eq (h : Linked L a z i u w) (hc : 0 < c) :
    (L.bare.bonds hc).size (a.seen z i,w) = size ((a,i),u) := by
  refine ((L.bare.bonds hc).vertex_count _).trans ?_
  exact congrArg (fun n : ℕ∞ => (n:ℝ≥0∞)) (ENat.card_congr (h.vertices hc))

theorem Linked.count_eq (h : Linked L a z i u w) (hc : 0 < c) :
    (L.bare.bonds hc).N (a.seen z i,w) = count (trim a u) i := by
  have hj : Set.InjOn (a.rank z i) ↑(arms (trim a u) i) :=
    (a.rank_inj z i).mono fun _ ht => (adj.mp (mem_filter.mp ht).1).1
  exact (congrArg Finset.card (h.rays hc)).trans (card_image_of_injOn hj)

theorem event {A : Set (State c W × Labels.Ω)} {B : Set (Exp c W)}
    (hf : MeasurableSet A) (hg : MeasurableSet B)
    (he : ∀ a z i u w, Linked L a z i u w → ((a.seen z i,w) ∈ A ↔ ((a,i),u) ∈ B)) :
    L.bare.seeds.μ A = experiment L B := by
  change (L.states.prod Labels.law) A = _
  rw [← lintegral_indicator_one hf,← lintegral_indicator_one hg]
  refine law_transfer (measurable_const.indicator hf) (measurable_const.indicator hg) ?_
  intro a z i u w h
  simp only [Set.indicator,he a z i u w h,Pi.one_apply]

theorem distribution {Y : Type} [MeasurableSpace Y]
    {f : State c W × Labels.Ω → Y} {g : Exp c W → Y}
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ a z i u w, Linked L a z i u w → f (a.seen z i,w) = g ((a,i),u)) :
    (L.states.prod Labels.law).map f = (experiment L).map g := by
  ext E hE
  rw [Measure.map_apply hf hE,Measure.map_apply hg hE]
  exact event (L:=L) (hf hE) (hg hE) (fun a z i u w h =>
    iff_of_eq (congrArg (· ∈ E) (he a z i u w h)))

theorem expectation
    {f : State c W × Labels.Ω → ℝ} {g : Exp c W → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ a z i u w, Linked L a z i u w → f (a.seen z i,w) = g ((a,i),u)) :
    (∫ x, f x ∂L.states.prod Labels.law) = ∫ x, g x ∂experiment L := by
  have hi : Measurable (id : ℝ → ℝ) := measurable_id
  exact (integral_map hf.aemeasurable hi.aestronglyMeasurable).symm.trans
    ((congrArg (fun m => ∫ y, id y ∂m) (distribution hf hg he)).trans
      (integral_map hg.aemeasurable hi.aestronglyMeasurable))

variable (L) (hc : 0 < c)

def percolation := (experiment L).real {v | Infinite (Cluster v)}

theorem event_eq : L.bare.percolation hc = percolation L := by
  exact congrArg ENNReal.toReal (event (L:=L)
    (measurableSet_eq_fun (L.bare.bonds hc).msize measurable_const) mpercolates
    (fun _ _ _ _ _ h => h.infinite hc))

theorem excess_eq :
    (∫ x, (L.bare.bonds hc).surplus x ∂(L.bare.bonds hc).μ) = ∫ v, excess v ∂experiment L :=
  expectation (L:=L) (L.bare.bonds hc).msurplus mexcess fun _ _ _ _ _ h => h.surplus hc

theorem inverse_eq :
    (∫ x, (L.bare.bonds hc).reciprocal x ∂(L.bare.bonds hc).μ) = ∫ v, inverse v ∂experiment L :=
  expectation (L:=L) (L.bare.bonds hc).mreciprocal minverse fun _ _ _ _ _ h =>
    congrArg (fun n : ℝ≥0∞ => n.toReal⁻¹) (h.size_eq hc)

end
end Bethe.Net.Bond
