module
public import Bethe.CMPorts
public import Bethe.ConditionalFields
public import Bethe.ProductEvents

@[expose] public section
namespace Bethe.CM.Config
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable (C : Config) {W c : ℝ} {D : Data W} (K : Fields D)

abbrev Colors (W : ℝ) := (C.V → Mark W) × (C.E → Mark W)
abbrev Sample (W : ℝ) := C.Wire × C.Colors W
abbrev Roots := Bool → C.V
abbrev Pair (W : ℝ) := C.Sample W × C.Roots

def fields : Measure (C.V → Mark W) := Measure.infinitePi fun v => K.kernel (C.deg v)
instance : IsProbabilityMeasure (C.fields K) := by unfold fields;infer_instance

def colors : Measure (C.Colors W) := (C.fields K).prod (copies C.E D.weights)
instance : IsProbabilityMeasure (C.colors K) := by unfold colors;infer_instance

/-- Uniform pairing with independent fields given the prescribed
degrees, independent edge weights and no conditioning on simplicity. -/
def law : Measure (C.Sample W) := (equiprobable C.Wire).prod (C.colors K)
instance : IsProbabilityMeasure (C.law K) := by unfold law;infer_instance

def roots : Measure C.Roots := copies Bool (equiprobable C.V)
instance : IsProbabilityMeasure C.roots := by unfold roots;infer_instance

def pairLaw : Measure (C.Pair W) := (C.law K).prod C.roots
instance : IsProbabilityMeasure (C.pairLaw K) := by unfold pairLaw;infer_instance

theorem roots_prob (r : C.Roots) : C.roots.real {r} = C.size⁻¹ ^ 2 := by
  have he : ({r} : Set C.Roots) = cyl id (fun i => {r i}) := by
    ext z; simp [cyl,funext_iff]
  rw [he,roots,copies,product_prob _ Function.injective_id (fun _ => measurableSet_singleton _)]
  simp [single_prob,size,sq]

def model (hc : 0 < c) (ω : C.Sample W) : Model ω.1.graph where
  c := c
  hc := hc
  b v := (ω.2.1 v).val
  w e := (ω.2.2 e).val
  hb v := (ω.2.1 v).property.1
  hw e := (ω.2.2 e).property.1

theorem bounded (hc : 0 < c) (ω : C.Sample W) : (C.model hc ω).Marks W :=
  ⟨le_trans (ω.2.1 (Classical.arbitrary _)).property.1
    (ω.2.1 (Classical.arbitrary _)).property.2,
    fun v => (ω.2.1 v).property.2,fun e => (ω.2.2 e).property.2⟩

def observable (hc : 0 < c) (ω : C.Sample W) := (C.model hc ω).original

theorem obs_meas (hc : 0 < c) : Measurable (C.observable (W:=W) hc) := by
  refine measurable_from_prod_countable_right fun σ => ?_
  change Measurable (fun z : C.Colors W =>
    log (σ.graph.Z c (fun v => (z.1 v).val) (fun e => (z.2 e).val)) / C.size)
  unfold Graph.Z Graph.weight Graph.clusters
  fun_prop

def see (hc : 0 < c) (P : Paint) (r : ℕ) (v : C.V) (ω : C.Sample W) :=
  (C.model hc ω).unroll.code P r v

theorem mark_meas (hc : 0 < c) (σ : C.Wire) (i : ℕ) :
    Measurable (fun z : C.Colors W => (C.model hc (σ,z)).portWeight i) := by
  by_cases he : ∃ t : σ.graph.Dart, number t = i
  · obtain ⟨t,rfl⟩ := he
    simp only [Model.portWeight_num]
    exact measurable_subtype_coe.comp ((measurable_pi_apply t.1).comp measurable_snd)
  have heq (z : C.Colors W) : (C.model hc (σ,z)).portWeight i = 0 :=
    Function.extend_apply' _ _ _ he
  simp_rw [heq]
  exact measurable_const

theorem see_meas (hc : 0 < c) (P : Paint) (r : ℕ) (v : C.V) :
    Measurable (C.see (W:=W) hc P r v) := by
  refine measurable_from_prod_countable_right fun σ => ?_
  induction r generalizing v with
  | zero =>
    exact meas_discrete number ((P.meas.comp (measurable_subtype_coe.comp
      ((measurable_pi_apply v).comp measurable_fst))).prodMk
        (measurable_const (a:=(σ.graph.portSet v).card)))
  | succ r ih =>
    refine meas_bag (F:=fun _ => σ.graph.portSet v)
      (f:=fun z i => (P.mark ((C.model hc (σ,z)).portWeight i),
        C.see hc P r (σ.graph.stepTo v i) (σ,z))) measurable_const (ih v) ?_
    exact fun i => (P.meas.comp (C.mark_meas hc σ i)).prodMk (ih _)

end
end Bethe.CM.Config
