module
public import Bethe.GWRecords

@[expose] public section
namespace Bethe.GW.Decor.Scheme
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Orchard
variable {W c : ℝ} {D : Data W} {ξ : Law}

variable [D.Positive] (S : Scheme D c ξ)

theorem graft_law : MeasurePreserving (graft c) ((D.bonds.prod D.palm).prod (copies ℕ S.law))
    S.law := by
  refine ⟨mgraft c,(MeasurableEmbedding.subtype_coe (good_m W c)).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe (mgraft c),S.include_map.map_eq]
  exact (S.step.comp ((MeasurePreserving.id _).prod (run S.include_map ℕ))).map_eq

theorem unpack_law :
    MeasurePreserving (unpack W c) S.law ((D.bonds.prod D.palm).prod (copies ℕ S.law)) :=
  MeasurePreserving.symm (unpack W c).symm S.graft_law

abbrev forest : Forest D where
  C := good W c
  μ := S.law
  view := (unpack W c).trans MeasurableEquiv.prodAssoc
  law := S.unpack_law.trans (measurePreserving_prodAssoc D.bonds D.palm _)

abbrev B := S.forest.branch

def numbers (z : ℕ → good W c) : Inputs W := fun i => read ((z i).val [])
def message (h : S.B.H) := update c h.1 (numbers h.2)

theorem mnumbers : Measurable (numbers (W:=W) (c:=c)) :=
  Measurable.of_eval fun i => mread.comp ((measurable_pi_apply []).comp
    (measurable_subtype_coe.comp (measurable_pi_apply i)))

theorem mmessage : Measurable S.message :=
  (update_m c).comp (measurable_fst.prodMk (mnumbers.comp measurable_snd))

theorem nn (hc : 0 < c) (h : S.B.H) : 0 ≤ S.message h :=
  add_nonneg h.1.2.property.1 (sum_nonneg fun i _ =>
    g_nn hc (numbers h.2 i).1.property.1 (le_max_left ..))

theorem inputs_eq (hc : 0 < c) (h : S.B.H) :
    S.B.row S.message (S.B.limbs h) = numbers h.2 := by
  funext i
  let x : good W c := h.2 i
  have he : (x.val []).2 = S.message ((x.val []).1.2,canopy x) :=
    congrArg Prod.snd (x.property [])
  change ( (x.val []).1.1.1,S.message ((x.val []).1.2,canopy x)) =
    ((x.val []).1.1.1,max 0 (x.val []).2)
  rw [he,max_eq_right (S.nn hc _)]

theorem process (hc : 0 < c) : S.B.Process S.message c := by
  refine ⟨S.mmessage,S.nn hc,Eventually.of_forall fun h => ?_⟩
  rw [Branch.rule,S.inputs_eq hc]
  rfl

theorem samples (h : D.R c ξ = ξ.μ) :
    MeasurePreserving (numbers (W:=W) (c:=c)) (copies ℕ S.law) (D.inputs ξ) :=
  run ((propagated h).comp (S.tip.comp S.include_map)) ℕ

theorem distribution (h : D.R c ξ = ξ.μ) :
    MeasurePreserving S.message S.B.ν ξ.μ :=
  (updated h).comp ((MeasurePreserving.id D.palm).prod (S.samples h))

theorem exact_law (hc : 0 < c) (h : D.R c ξ = ξ.μ) : (S.process hc).law = ξ := by
  have hh : (S.process hc).law.μ = ξ.μ := (S.distribution h).map_eq
  generalize (S.process hc).law = y at *
  cases y
  cases ξ
  simp only [Law.mk.injEq] at *
  exact hh

end
end Bethe.GW.Decor.Scheme
