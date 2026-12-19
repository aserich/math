module
public import OrdinaryGaussian
public import RowLP.Exchangeable

@[expose] public section
open MultiView.Many MultiView.Gaussian MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open scoped MatrixOrder
noncomputable section
namespace RowLP.Common
variable {V D I : Type*} [Fintype V] [LinearOrder V] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] {ρ h : ℝ}

theorem full_range {C : Joint V D} (hc : C.PosDef) :
    Function.Surjective (synth I C).mulVec := by
  have hh : IsUnit (CFC.sqrt C * CFC.sqrt C) := by
    rw [CFC.sqrt_mul_sqrt_self C hc.posSemidef.nonneg]
    exact hc.isUnit
  have hs := mulVec_surjective_iff_isUnit.mpr (isUnit_of_mul_isUnit_left hh)
  intro y
  choose x hx using (fun i : I => hs (fun z => y ((z.1,i),z.2)))
  refine ⟨fun z => x z.1 z.2, ?_⟩
  funext ⟨⟨a,i⟩,d⟩
  simpa [synth,mulVec,dotProduct,Fintype.sum_prod_type] using congrFun (hx i) (a,d)

theorem open_event {C : Joint V D} (hc : C.PosDef)
    {U : Set (Coord V I D → ℝ)} (ho : IsOpen U) (hne : U.Nonempty) :
    0 < stdGaussian (EuclideanSpace ℝ (Input V I D))
      {x | synth I C *ᵥ x.ofLp ∈ U} := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    ⟨fun _ h n hz => (h.measure_pos volume n).ne'
      ((gaussianReal_absolutelyContinuous' 0 one_ne_zero) hz)⟩
  rw [← map_pi_eq_stdGaussian,Measure.map_apply (by fun_prop) (by
    exact (ho.preimage (f := fun x : EuclideanSpace ℝ (Input V I D) => synth I C *ᵥ x.ofLp)
      (Continuous.matrix_mulVec continuous_const (by fun_prop))).measurableSet)]
  change 0 < (Measure.pi (fun _ : Input V I D => gaussianReal 0 1)) ((synth I C).mulVec ⁻¹' U)
  exact (ho.preimage (Continuous.matrix_mulVec continuous_const continuous_id)).measure_pos _
    (hne.preimage (full_range hc))

omit [Fintype I] [DecidableEq I] in
theorem score_continuous (C : Joint V D) :
    Continuous (Statement.score (I:=I) C) := by
  unfold Statement.score dotProduct mulVec
  fun_prop

