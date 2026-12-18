module
public import Bethe.HalfTree

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {W c : ℝ} {D : Data W} (B : Branch D)

abbrev armLaw : Measure B.Arm := D.bonds.prod B.ν
abbrev grove := copies ℕ B.armLaw
abbrev vertices : Measure B.V := D.sites.prod B.grove
abbrev edges : Measure B.Link := B.ν.prod B.armLaw
def reflect (a : B.Link) : B.Link := (a.2.2,a.2.1,a.1)
def observe {A : Type} (f : B.V → ℕ → A) (a : B.Link) :=
  f (B.attach a.1 a.2.1 a.2.2) (B.port a.1)

theorem reflected : MeasurePreserving B.reflect B.edges B.edges :=
  (rot D.bonds B.ν B.ν).comp (((MeasurePreserving.id D.bonds).prod
    (swapped B.ν B.ν)).comp (rot B.ν D.bonds B.ν))

theorem mobserve {A : Type} [MeasurableSpace A] {f : B.V → ℕ → A}
    (hf : ∀ i, Measurable (fun v => f v i)) :
    Measurable (B.observe f) :=
  meas_select (f:=fun (a : B.Link) i => f (B.attach a.1 a.2.1 a.2.2) i)
    (fun i => (hf i).comp B.mattach) (B.mport.comp measurable_fst)

variable [D.Positive]

theorem spread :
    MeasurePreserving (fun a : B.Link => (B.tip a.1,a.2,B.limbs a.1))
      B.edges (D.palm.prod (B.armLaw.prod B.grove)) :=
  ((MeasurePreserving.id D.palm).prod (swapped B.grove B.armLaw)).comp
    ((measurePreserving_prodAssoc D.palm B.grove B.armLaw).comp
      (B.law.prod (MeasurePreserving.id B.armLaw)))

/-- Under incidence sampling the two halves are iid, independent of the bond. -/
theorem incidence (f : B.V → ℕ → ℝ≥0∞) (hf : ∀ i, Measurable (fun v => f v i)) :
    (∫⁻ v, ∑ i ∈ range v.1.1, f v i ∂B.vertices) =
    ENNReal.ofReal D.mean * ∫⁻ a, B.observe f a ∂B.edges := by
  let g (a : Tip W × B.Arm × (ℕ → B.Arm)) :=
    f (root a.1,splice (slot a.1) a.2.1 a.2.2) (slot a.1)
  have hg : Measurable g :=
    meas_select (f:=fun (a : Tip W × B.Arm × (ℕ → B.Arm)) i => f (root a.1, splice i a.2.1 a.2.2) i) (fun i =>
      (hf i).comp ((mroot.comp measurable_fst).prodMk ((msplice i).comp measurable_snd)))
        (mslot.comp measurable_fst)
  have hu : Measurable fun v : B.V => ∑ i ∈ range v.1.1, f v i :=
    meas_sum (meas_discrete range measurable_fst.fst) hf
  have he : (∫⁻ a, B.observe f a ∂B.edges) =
      ∫⁻ t, ∫⁻ z, g (t,z) ∂B.armLaw.prod B.grove ∂D.palm :=
    (B.spread.lintegral_comp hg).trans (lintegral_prod _ hg.aemeasurable)
  rw [he,lintegral_prod _ hu.aemeasurable,← D.size_bias _ hg.lintegral_prod_right']
  refine lintegral_congr fun s => (lintegral_finsetSum (range s.1)
    (f:=fun i z => f (s,z) i) fun i _ => (hf i).comp (measurable_const.prodMk measurable_id)).trans ?_
  refine sum_congr rfl fun i hi => Eq.symm ?_
  have he' : root (point i s) = s := root_point (mem_range.mp hi)
  simp only [g,he']
  exact (plant B.armLaw i).lintegral_comp (f:=fun z => f (s,z) i)
    ((hf i).comp (measurable_const.prodMk measurable_id))

theorem balanced (f : B.V → ℕ → ℝ≥0∞) (hf : ∀ i, Measurable (fun v => f v i)) :
    (∫⁻ v, ∑ i ∈ range v.1.1, f v i ∂B.vertices) =
      ∫⁻ v, ∑ i ∈ range v.1.1, f (B.move v i) (B.back v i) ∂B.vertices := by
  let g (v : B.V) (i : ℕ) := f (B.move v i) (B.back v i)
  have hg (i : ℕ) : Measurable (fun v => g v i) :=
    meas_select (f:=fun v j => f (B.move v i) j) (fun j => (hf j).comp (B.mmove i)) (B.mback i)
  rw [B.incidence f hf,B.incidence g hg,← B.reflected.lintegral_comp (B.mobserve hf)]
  congr 1
  apply lintegral_congr
  intro a
  simp [observe,reflect,g]

end
end Bethe.GW.Branch
