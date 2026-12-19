module
public import OddSpin.SampleMoments

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # A Borel kernel as a random point of the weak probability space

For the directing measure we must take the Borel σ-field of the weak
topology. We use a countable separating family of evaluations and the
measurable embedding theorem. No continuity of the mark in its root is
required.
-/
open MeasurableSpace
open scoped ENNReal

variable {V D A : Type} [MeasurableSpace V] [CountablyGenerated V]
  [MeasurableSpace D] [StandardBorelSpace D] [MeasurableSpace A]

lemma detect_law (v : D → ProbabilityMeasure V)
    (hi : Function.Injective v) (hv : Measurable fun d => (v d).toMeasure)
    {r : A → D} (hr : Measurable fun a => (v (r a)).toMeasure) : Measurable r := by
  classical
  let G := ↥(countableGeneratingSet V)
  let : Countable G := (countable_countableGeneratingSet (α:=V)).to_subtype
  let sets (I : Finset G) := ⋂ i ∈ (I : Set G), i.val
  have hm (I : Finset G) : MeasurableSet (sets I) :=
    MeasurableSet.biInter I.countable_toSet fun i _ => measurableSet_countableGeneratingSet i.prop
  have hg : ‹MeasurableSpace V› = generateFrom (range sets) := by
    refine le_antisymm ?_ (generateFrom_le (by rintro _ ⟨i,rfl⟩; exact hm i))
    refine generateFrom_countableGeneratingSet (α:=V) ▸ generateFrom_mono ?_
    intro s hs
    exact ⟨{⟨s,hs⟩},by simp [sets]⟩
  have hp : IsPiSystem (range sets) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact ⟨i ∪ j,by simp only [sets,Finset.coe_union,biInter_union]⟩
  let e (x : D) (I : Finset G) := (v x).toMeasure (sets I)
  have he : Measurable e := measurable_pi_iff.mpr fun i =>
    (Measure.measurable_coe (hm i)).comp hv
  have hinj : Function.Injective e := by
    intro x y heq
    apply hi
    apply ProbabilityMeasure.toMeasure_injective
    refine Measure.ext_of_generateFrom_of_iUnion (range sets) (fun _ => univ) hg hp
      (iUnion_const univ) (fun _ => ⟨∅, by simp [sets]⟩) (fun _ => measure_ne_top _ _) ?_
    rintro _ ⟨i,rfl⟩
    exact congrFun heq i
  exact (he.measurableEmbedding hinj).measurable_comp_iff.mp
    (measurable_pi_iff.mpr (fun i => (Measure.measurable_coe (hm i)).comp hr))



/- Conditional distribution of the image of one uniform seed. -/
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
def randomLaw (f : α → U → β) (_hf : Measurable (Function.uncurry f)) (x : α) :
    ProbabilityMeasure β :=
  ⟨Measure.map (f x) volume,inferInstance⟩

lemma kernel_meas (f : α → U → β) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => (randomLaw f hf x).toMeasure) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he (x : α) : (randomLaw f hf x).toMeasure s = volume ((f x) ⁻¹' s) :=
    Measure.map_apply (show Measurable (f x) from hf.comp measurable_prodMk_left) hs
  simp_rw [he]
  exact measurable_measure_prodMk_left (hf hs)

def Mark.spins (X : Literal.Mark) (u s : U) : Val := ⟨X.spin u s,abs_le.mp (X.bound u s)⟩

@[fun_prop] lemma Mark.spins_meas (X : Literal.Mark) :
    Measurable (Function.uncurry X.spins) := X.measurable.subtype_mk

def Mark.child (X : Literal.Mark) (u : U) : Child := randomLaw X.spins X.spins_meas u

lemma compact_standard (E : Type) [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [CompactSpace E] [MeasurableSpace E] [BorelSpace E] : StandardBorelSpace E := by
  let : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  infer_instance

lemma Mark.meas_child (X : Literal.Mark) : Measurable X.child := by
  have := compact_standard Child
  exact detect_law (fun d : Child => d) Function.injective_id Tree.meas_child
    (kernel_meas X.spins X.spins_meas)

def Mark.directing (X : Literal.Mark) : Directing :=
  ⟨Measure.map X.child volume,inferInstance⟩


lemma image_law (X : Literal.Mark) (u : U) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ s, f (X.spin u s)) =
      ∫ s, f ((Tree.generate X.directing).spin (X.child u) s) := by
  have hd : Measurable (Tree.draw (X.child u)) :=
    draw_meas.comp (measurable_const.prodMk measurable_id)
  have he : Measure.map (X.spins u) volume =
      Measure.map (Tree.draw (X.child u)) volume := (draw_law (X.child u)).symm
  have hh : Measurable (fun x : Val => f x.val) := hf.comp measurable_subtype_coe
  simpa only [integral_map (show Measurable (X.spins u) from
    X.spins_meas.comp measurable_prodMk_left).aemeasurable hh.aestronglyMeasurable,
    integral_map hd.aemeasurable hh.aestronglyMeasurable]
    using! congrArg (fun μ : Measure Val => ∫ x, f x.val ∂μ) he

variable {X Y : Literal.Mark} {x : Moment.Box forest} {m a b : ℝ} {p : ℕ}

def Samples.direct (R : Samples Y.base X.base 0) :
    Samples Y.base (Tree.generate X.directing) 0 where
  root := X.child ∘ R.root
  law_root := (show MeasurePreserving X.child volume X.directing.toMeasure from
    ⟨X.meas_child,rfl⟩).comp R.law_root
  law_leaf u g hg hb := by
    refine (R.law_leaf u g hg hb).trans ?_
    have hm : Measurable (fun s => mix 0 (g s) (g (-s))) := by
      unfold mix
      exact ((hg.const_mul _).add ((hg.comp measurable_id.neg).const_mul _)).div_const _
    exact image_law X (R.root u) hm

lemma child_meas (X : Literal.Mark) (l : ℕ) : Measurable (fun u => childMoment X u l) :=
  by
    unfold childMoment
    apply meas_int
    exact (X.measurable.pow_const l)
 
lemma rekey_law (r : U → U) (hr : MeasurePreserving r)
    (h : HasOneStepLaw x m (X.rekey r hr.measurable)) : HasOneStepLaw x m X := by
  intro i
  filter_upwards [h i] with T ht
  apply ht.trans
  let A := parts T m (Finset.range (degree i))
  have hm : Measurable (fun u => ∏ B ∈ A, childMoment X u B.card) :=
    Finset.measurable_prod _ fun _ _ => child_meas _ _
  have he := integral_map (μ:=volume) hr.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hr.map_eq] at he
  exact he.symm

/-- A conditionally symmetric mark is represented faithfully by
its directing distribution, both in the tree law and in the cost. -/
theorem faithful (hs : ConditionallySymmetric X) (hm : m ∈ Ioo (0:ℝ) 1)
    (ha : Tiny a) (p : ℕ) (b : ℝ) :
    HasOneStepLaw (symmetric m X.directing) m X ∧
      J (X.one hm) p b a = OneStep.J (Tree.generate X.directing) 0 p b a m := by
  obtain ⟨r,hr,⟨R⟩⟩ := conditional_draw hs
  have hh := small_fan ha hm
  exact ⟨rekey_law r hr (R.direct.hasLaw hm.2.le),
    ((Samples.pure X id (MeasurePreserving.id volume)).cost hh p b).trans
      (((Samples.pure X r hr).cost hh p b).symm.trans (R.direct.cost hh p b))⟩

end
end OddSpin.Literal
