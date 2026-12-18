module
public import Bethe.GWStationary

@[expose] public section
namespace Bethe.GW.Decor
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Orchard
variable {W c : ℝ} {D : Data W} {ξ : Law}

abbrev Local (W : ℝ) := Bond W × Tip W
abbrev Record (W : ℝ) := Local W × ℝ
abbrev Raw (W : ℝ) := Orchard (Record W)

def read (r : Record W) : Input W := (r.1.1.1,max 0 r.2)
def out (c : ℝ) (z : Bond W × Tip W × Inputs W) : Record W :=
  ((z.1,z.2.1),update c z.2.1 z.2.2)

def emit (c : ℝ) (a : Local W) (f : ℕ → Record W) : Record W :=
  (a,update c a.2 (read ∘ f))

theorem mread : Measurable (read (W:=W)) :=
  measurable_fst.fst.fst.prodMk (measurable_const.max measurable_snd)
theorem mout (c : ℝ) : Measurable (out (W:=W) c) :=
  (measurable_fst.prodMk measurable_snd.fst).prodMk ((update_m c).comp measurable_snd)
theorem memit (c : ℝ) : Measurable (Function.uncurry (emit (W:=W) c)) :=
  measurable_fst.prodMk ((update_m c).comp (measurable_fst.snd.prodMk
    (Measurable.of_eval fun i => mread.comp ((measurable_pi_apply i).comp measurable_snd))))

def frontier (D : Data W) (c : ℝ) (ξ : Law) : Measure (Record W) :=
  (D.bonds.prod (D.senders ξ)).map (out c)

variable [D.Positive]

instance (D : Data W) [D.Positive] (c : ℝ) (ξ : Law) : IsProbabilityMeasure (frontier D c ξ) :=
  map_prob _ (mout c)

theorem marked (D : Data W) [D.Positive] (c : ℝ) (ξ : Law) :
    MeasurePreserving Prod.fst (frontier D c ξ) (D.bonds.prod D.palm) := by
  refine ⟨measurable_fst,?_⟩
  rw [frontier,Measure.map_map measurable_fst (mout c)]
  exact ((MeasurePreserving.id D.bonds).prod
    (measurePreserving_fst (μ:=D.palm) (ν:=D.inputs ξ))).map_eq

omit [D.Positive] in
theorem updated (h : D.R c ξ = ξ.μ) :
    MeasurePreserving (fun z : Tip W × Inputs W => update c z.1 z.2) (D.senders ξ) ξ.μ :=
  ⟨update_m c,h⟩

theorem propagated (h : D.R c ξ = ξ.μ) :
    MeasurePreserving read (frontier D c ξ) (D.weights.prod ξ.μ) := by
  have he : MeasurePreserving (fun u : ℝ => max 0 u) ξ.μ ξ.μ :=
    (MeasurePreserving.id ξ.μ).congr (measurable_const.max measurable_id)
      (ξ.nonneg.mono fun _ hu => (max_eq_right hu).symm)
  refine ⟨mread,?_⟩
  rw [frontier,Measure.map_map mread (mout c)]
  exact ((measurePreserving_fst (μ:=D.weights) (ν:=Labels.unitLaw)).prod
    (he.comp (updated h))).map_eq

theorem advances (h : D.R c ξ = ξ.μ) :
    MeasurePreserving (Function.uncurry (emit c))
      ((D.bonds.prod D.palm).prod (copies ℕ (frontier D c ξ))) (frontier D c ξ) := by
  have ht := ((MeasurePreserving.id D.bonds).prod
    ((MeasurePreserving.id D.palm).prod (run (propagated h) ℕ))).comp
      (measurePreserving_prodAssoc D.bonds D.palm _)
  have he : MeasurePreserving (out c) (D.bonds.prod (D.senders ξ)) (frontier D c ξ) :=
    ⟨mout c,rfl⟩
  exact he.comp ht

/-- An incoming message may be dependent on its own tip and
descendants. Its connecting bond remains independent. -/
theorem whole (h : D.R c ξ = ξ.μ) :
    ∃ μ : Measure (Raw W), ∃ _ : IsProbabilityMeasure μ,
      MeasurePreserving (fun x => x []) μ (frontier D c ξ) ∧
        MeasurePreserving (combine (emit c)) ((D.bonds.prod D.palm).prod (copies ℕ μ)) μ :=
  stationary (advances h)

end
end Bethe.GW.Decor
