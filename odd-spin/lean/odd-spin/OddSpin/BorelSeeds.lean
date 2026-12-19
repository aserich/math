module
public import OddSpin.WeakMeasure
public import OddSpin.MeshCompletion
public import OddSpin.FinitePrefix

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # The uniform-seed convention and nested Borel laws

A hierarchy may be sampled one coordinate at a time. Conversely the
law at a cut can be obtained by integrating out just the fresh coordinate
of a measurable mark. The innermost level has exponent one. Its binary
mean is exactly the magnetization passed by the mark.
-/
open TopologicalSpace

variable {V : Type} [MeasurableSpace V] [TopologicalSpace V] [BorelSpace V]
  [MetrizableSpace V]

lemma measurable_law [MeasurableSpace (ProbabilityMeasure V)] [BorelSpace (ProbabilityMeasure V)] :
    Measurable (fun ν : ProbabilityMeasure V => ν.toMeasure) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    ((BorelSpace.measurable_eq (α := V)).trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed ?_ ?_ ?_ ?_
  · simp
  · intro s hs
    apply UpperSemicontinuous.measurable
    rw [upperSemicontinuous_iff_limsup_le]
    intro ν
    exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (tendsto_id (x := 𝓝 ν)) hs
  · intro s hs h
    simp_rw [measure_compl hs (measure_ne_top _ _),measure_univ]
    exact measurable_const.sub h
  · intro f hd hm h
    simp_rw [measure_iUnion hd hm]
    exact Measurable.tsum h

variable {m : ℝ} {ms : List ℝ}
lemma meas_unroll : Measurable (fun x : Nested (m::ms) => (unroll x).toMeasure) := by
  let : MeasurableSpace (ProbabilityMeasure (Nested ms)) := borel _
  have : BorelSpace (ProbabilityMeasure (Nested ms)) := ⟨rfl⟩
  exact measurable_law (V:=Nested ms)

lemma hasSampler (m : ℝ) (ms : List ℝ) :
    ∃ r : Nested (m::ms) → U → Nested ms,
      Measurable (Function.uncurry r) ∧
        ∀ x, Measure.map (r x) volume = (unroll x).toMeasure := by
  have := compact_standard (Nested ms)
  have he : Nonempty (Nested ms) := ⟨injectMark (fixed false ms)⟩
  let K : ProbabilityTheory.Kernel (Nested (m::ms)) (Nested ms) :=
    ⟨_,meas_unroll⟩
  have : ProbabilityTheory.IsMarkovKernel K := ⟨fun x => (unroll x).prop⟩
  exact K.exists_measurable_map_eq_unitInterval

/-- The extra cut at height one encodes an ordinary binary spin. -/
def polar (x : Nested [1]) : ℝ :=
  ∫ b : Bool, sign b ∂(unroll x).toMeasure

lemma polar_cont : Continuous polar := by
  have h : Continuous (unroll (m:=1) (ms:=[])) := continuous_id
  exact ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp h
    (BoundedContinuousFunction.mkOfCompact (⟨sign,continuous_of_discreteTopology⟩ : C(Bool,ℝ)))

lemma polar_bound (x : Nested [1]) : |polar x| ≤ 1 := by
  let μ : Measure Bool := (unroll x).toMeasure
  have : IsProbabilityMeasure μ := (unroll x).prop
  change |∫ b, sign b ∂μ| ≤ 1
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C:=1) (Eventually.of_forall fun b =>
    (Real.norm_eq_abs _).trans_le (abs_sign b).le)).trans (by rw [probReal_univ,mul_one])

lemma polar_atomic (x : Layer.Spin [1]) : polar (injectMark x) = Layer.pol x := by
  change (∫ b : Bool, sign b ∂(atoms (fun z : Tower Bool [] => atom z) (kids x)).toMeasure) = _
  rw [atoms_avg]
  rfl

def encodeBit (x : Val) : Nested [1] := injectMark (polarized x.val)

lemma polar_encode (x : Val) : polar (encodeBit x) = x.val :=
  (polar_atomic _).trans (polarized_pol (abs_le.mpr x.prop))

lemma mix_polar (x : Nested [1]) (g : Bool → ℝ) :
    (∫ b : Bool, g b ∂(unroll x).toMeasure) = mix (polar x) (g false) (g true) := by
  let μ : Measure Bool := (unroll x).toMeasure
  have : IsProbabilityMeasure μ := (unroll x).prop
  have h (b : Bool) : g b =
      (g false+g true)/2 + ((g false-g true)/2) * sign b := by cases b <;> simp [sign] <;> ring
  change (∫ b, g b ∂μ) = mix (∫ b, sign b ∂μ) _ _
  have hi : Integrable sign μ := int_bdd (measurable_of_countable sign) (fun b => (abs_sign b).le)
  rw [integral_congr_ae (Eventually.of_forall h),
    integral_add (integrable_const _) (hi.const_mul _),
    integral_const,integral_const_mul,probReal_univ,one_smul,mix]
  ring

lemma encode_cont : Continuous encodeBit := by
  change Continuous (fun x : Val => (unroll (encodeBit x) : ProbabilityMeasure Bool))
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  let f : Bool → ℝ := g
  have hh : Continuous (fun x : Val => mix x.val (f false) (f true)) := by unfold mix; fun_prop
  refine hh.congr fun x => ?_
  have he := mix_polar (encodeBit x) f
  rw [polar_encode] at he
  exact he.symm


end
end OddSpin.Literal
