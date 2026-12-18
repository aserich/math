module
public import Bethe.UniformPairs
public import Bethe.GraphReindex

@[expose] public section
namespace Bethe.CM.Config
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {C : Config} {W c : ℝ} {D : Data W}


namespace Wire
variable {σ τ : C.Wire} (h : τ.matching = σ.matching)

include h

theorem same_mate (s : C.Stub) : τ.mate s = σ.mate s :=
  congrFun (congrArg Subtype.val h) s

theorem edge_of_side (e : C.E) (b : Bool) :
    σ.edge (τ.put (e,b)) = σ.edge (τ.put (e,true)) := by
  cases b
  · rw [← σ.edge_mate (τ.put (e,true)),← same_mate h]
    simp [mate,flipSide]
  rfl

theorem cancel (e : C.E) :
    τ.edge (σ.put (σ.edge (τ.put (e,true)),true)) = e := by
  rw [← edge_of_side h.symm _ (σ.put.symm (τ.put (e,true))).2]
  simp [edge]

omit h in
def rename (h : τ.matching = σ.matching) : Equiv.Perm C.E where
  toFun e := σ.edge (τ.put (e,true))
  invFun e := τ.edge (σ.put (e,true))
  left_inv := cancel h
  right_inv := cancel h.symm

omit h in
def reindex (h : τ.matching = σ.matching) : Graph.Reindex τ.graph σ.graph where
  v := Equiv.refl _
  e := rename h
  ends e := by
    change σ.graph.link (σ.edge (τ.put (e,true))) (τ.put (e,true)).1 (τ.put (e,false)).1
    have hh : τ.put (e,false) = σ.mate (τ.put (e,true)) := by
      rw [← same_mate h]
      simp [mate,flipSide]
    rw [hh]
    generalize τ.put (e,true) = s
    obtain ⟨⟨t,_|_⟩,rfl⟩ := σ.put.surjective s
    · right;simp [edge,mate,flipSide,graph]
    left;simp [edge,mate,flipSide,graph]

end Wire

abbrev Unordered (C : Config) (W : ℝ) := C.Matching × C.Colors W

def matchedLaw (C : Config) (K : Fields D) :=
  (equiprobable C.Matching).prod (C.colors K)

instance (C : Config) (K : Fields D) : IsProbabilityMeasure (C.matchedLaw K) := by
  unfold matchedLaw; infer_instance

def orderEdges (σ : C.Wire) (v : C.Colors W) : C.Colors W :=
  (v.1,v.2 ∘ Wire.rename σ.matching.realizes)

def forget (v : C.Sample W) : C.Unordered W := (v.1.matching,orderEdges v.1 v.2)

theorem relabel (K : Fields D) (σ : C.Wire) :
    MeasurePreserving (orderEdges σ) (C.colors K) (C.colors K) := by
  let e := Wire.rename σ.matching.realizes
  have he : MeasurePreserving (fun z : C.E → Mark W => z ∘ e)
      (copies C.E D.weights) (copies C.E D.weights) :=
    ⟨Measurable.of_eval (fun j => measurable_pi_apply (e j)),
       Measure.map_infinitePi_infinitePi_of_inj e.injective⟩
  exact (MeasurePreserving.id (C.fields K)).prod he

theorem matched (C : Config) (K : Fields D) :
    MeasurePreserving forget (C.law K) (C.matchedLaw K) :=
  (Wire.uniform_matching C).skew_product (g:=orderEdges)
    (measurable_from_prod_countable_right fun σ => (relabel K σ).measurable)
    (Eventually.of_forall fun σ => (relabel K σ).map_eq)

def original (C : Config) (hc : 0 < c) (x : C.Unordered W) :=
  C.observable hc (x.1.realize,x.2)

theorem original_meas (C : Config) (hc : 0 < c) :
    Measurable (C.original (W:=W) hc) :=
  (C.obs_meas hc).comp (((measurable_of_countable Matching.realize).comp measurable_fst).prodMk
    measurable_snd)

theorem original_eq (C : Config) (hc : 0 < c) (v : C.Sample W) :
    C.original hc (forget v) = C.observable hc v := by
  let E := Wire.reindex v.1.matching.realizes
  have he := E.partition c (fun j => (v.2.1 j).val) (fun e => (v.2.2 e).val)
  exact congrArg (fun t => log t / C.size) he

end
end Bethe.CM.Config
