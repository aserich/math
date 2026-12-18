module
public import Bethe.RawEdges

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


namespace Lens
open Pair
variable {D : Lens W} {z z' : Pair c W} {m n d : ℕ} {μ : Measure (Root c W)}

theorem project (h : D.signature z n = D.signature z' n) (hm : m ≤ n) :
    D.signature z m = D.signature z' m := by
  obtain ⟨hl,hh⟩ := Prod.mk.inj (number_inj h)
  obtain ⟨hw,hr⟩ := Prod.mk.inj hh
  exact congrArg number (Prod.ext (code_map (code_mono hl hm) (D.finer hm))
    (Prod.ext (D.finer hm _ _ hw) (code_map (code_mono hr hm) (D.finer hm))))

theorem cylinder (D : Lens W) (s : Finset ℕ) (B : Set (↥s → ℕ)) :
    ∃ (n : ℕ) (A : Set ℕ), ∀ z : Pair c W, s.restrict (D.signature z) ∈ B ↔
      D.signature z n ∈ A := by
  let n := s.sup id
  refine ⟨n,(fun z : Pair c W => D.signature z n) ''
    {z | s.restrict (D.signature z) ∈ B},fun z => ⟨fun h => ⟨_,h,rfl⟩,?_⟩⟩
  rintro ⟨z',h',he⟩
  have hh : s.restrict (D.signature z) = s.restrict (D.signature z') := by
    funext j
    exact project he.symm (le_sup (f:=id) j.property)
  rw [hh];exact h'

def Balanced (D : Lens W) (μ : Measure (Root c W)) :=
  ∀ (d n : ℕ) (A : Set ℕ),
    edgeMeasure μ d {z | D.signature z n ∈ A} =
    edgeMeasure μ d {z | D.signature (rev z) n ∈ A}

theorem Balanced.map_eq [IsProbabilityMeasure μ] (h : D.Balanced μ) (d : ℕ) :
    (edgeMeasure μ d).map D.signature = (edgeMeasure μ d).map (D.signature ∘ rev) := by
  let P (s : Finset ℕ) := ((edgeMeasure μ d).map D.signature).map
    (fun z : Signature => s.restrict z)
  have he : IsProjectiveLimit ((edgeMeasure μ d).map D.signature) P := fun _ => rfl
  refine he.unique ?_
  intro s
  change Measure.map _ _ = Measure.map _ _
  rw [Measure.map_map s.measurable_restrict (D.msig.comp mrev),
    Measure.map_map s.measurable_restrict D.msig]
  ext B hB
  obtain ⟨n,A,ha⟩ := D.cylinder (c:=c) s B
  rw [Measure.map_apply (s.measurable_restrict.comp (D.msig.comp mrev)) hB,
    Measure.map_apply (s.measurable_restrict.comp D.msig) hB]
  exact (congrArg (edgeMeasure μ d) (Set.ext fun z => ha (rev z))).trans
    ((h d n A).symm.trans (congrArg (edgeMeasure μ d) (Set.ext fun z => (ha z).symm)))

theorem Balanced.cost_map [IsProbabilityMeasure μ] (hc : 0 < c) (h : D.Balanced μ)
    {f : Cost c W} (hm : MeasCost f) (hi : Invariant f) (d : ℕ) :
    let g : Pair c W → ℝ≥0∞ := Pair.cost (fun a => f (plain hc a))
    (edgeMeasure μ d).map g = (edgeMeasure μ d).map (g ∘ rev) := by
  intro g
  have hg : Measurable g := mcost (fun i j => (hm i j).comp (mplain hc))
  ext B hB
  obtain ⟨A,hA,hg'⟩ := descend_event mvalid (hg hB) D.msig (by
    intro e he z hz hez
    obtain ⟨E,h₁,h₂,h₃,h₄⟩ := signature_iso hc he hz hez
    have hh := hi E _ h₁ _ h₂
    rw [h₃,h₄] at hh
    change g e ∈ B ↔ g z ∈ B
    exact iff_of_eq (congrArg (· ∈ B) (show g e = g z from hh)))
  have he := congrArg (fun m : Measure Signature => m A) (h.map_eq d)
  simp only [Measure.map_apply D.msig hA,Measure.map_apply (D.msig.comp mrev) hA] at he
  rw [Measure.map_apply hg hB,Measure.map_apply (hg.comp mrev) hB]
  refine Eq.trans ?_ (he.trans ?_)
  · refine measure_congr ?_
    filter_upwards [selected_ae μ d] with z hz
    exact (hg' z hz).symm
  refine measure_congr ?_
  filter_upwards [selected_ae μ d] with z hz
  exact (hg' (rev z) (valid_rev hz))

end Lens
end
end Bethe.Net
