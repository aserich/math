module
public import OddSpin.TapeSpins
public import OddSpin.AtomicLaw
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Probability laws supported on a dense set
Finite laws on a dense family of atoms are weakly dense. The same
sequence approximates the integrals of all bounded continuous tests. -/
open Set TopologicalSpace
variable {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X]

def atoms (f : Y → X) (P : Law Y) : ProbabilityMeasure X :=
  draw P.w (fun i => (P.pos i).le) P.total (f ∘ P.val)

lemma atoms_avg (f : Y → X) (P : Law Y) (g : X → ℝ) :
    (∫ x, g x ∂(atoms f P).toMeasure) = P.avg (g ∘ f) := by
  rw [atoms,draw_int]
  rfl

lemma atomic_simple (μ : ProbabilityMeasure X) (v : SimpleFunc X X)
    (f : Y → X) (h : ∀ x, v x ∈ range f) :
    ∃ P : Law Y, ∀ g : X → ℝ, (∫ x, g x ∂(atoms f P).toMeasure) =
      ∫ x, g (v x) ∂μ.toMeasure := by
  have hh (i : v.range) : i.val ∈ range f := by
    obtain ⟨x,hx⟩ := SimpleFunc.mem_range.mp i.property
    rw [←hx]; exact h x
  choose z hz using hh
  let w (i : v.range) (x : X) := yes (v x=i.val)
  have hw (i) : Integrable (w i) μ.toMeasure :=
    Integrable.of_bound (yes_meas
      (v.measurable (measurableSet_singleton i.val))).aestronglyMeasurable 1
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (yes_bd _))
  let p (i : v.range) := ∫ x, w i x ∂μ.toMeasure
  have he (g : X → ℝ) :
      ∑ i, p i*g (f (z i)) = ∫ x, g (v x) ∂μ.toMeasure := by
    simp only [p,← integral_mul_const,hz]
    rw [← integral_finsetSum _ (fun i _ => (hw i).mul_const _)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    let i : v.range := ⟨v x,v.mem_range_self x⟩
    dsimp only
    rw [Finset.sum_eq_single i]
    · simp [w,i]
    · intro j _ hj
      unfold w
      rw [no_of (show v x ≠ j.val from fun he => hj (Subtype.ext he.symm)),zero_mul]
    exact fun hn => False.elim (hn (Finset.mem_univ _))
  have hs : ∑ i, p i = 1 := by simpa using he (fun _ => 1)
  obtain ⟨Q,hQ⟩ := finite_draw p (fun _ => integral_nonneg fun _ => by unfold w; unfold yes; split <;> norm_num) hs
  refine ⟨Q.map z,fun g => ?_⟩
  rw [atoms_avg,Law.map_avg,hQ]
  exact he g

lemma atoms_dense {f : Y → X} (hd : DenseRange f) : DenseRange (atoms f) := by
  intro μ
  have hx : Nonempty X := ⟨(show ∀ᵐ _ : X ∂μ.toMeasure, True from Eventually.of_forall fun _ => trivial).exists.choose⟩
  have hn := hd.nonempty
  obtain ⟨y⟩ := hn
  let : MetricSpace X := metrizableSpaceMetric X
  have hy : f y ∈ range f := mem_range_self y
  let v := SimpleFunc.approxOn id measurable_id (range f) (f y) hy
  have hc (x : X) : Tendsto (fun n => v n x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_approxOn measurable_id hy (hd x)
  choose P hP using fun n => atomic_simple μ (v n) f (SimpleFunc.approxOn_mem measurable_id hy n)
  have ht : Tendsto (fun n => atoms f (P n)) atTop (𝓝 μ) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => ?_
    simp_rw [hP]
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun n => (g.continuous.measurable.comp (v n).measurable).aestronglyMeasurable)
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => g.norm_coe_le_norm _)
      (Eventually.of_forall fun x => (g.continuous.tendsto _).comp (hc x))
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun _ => mem_range_self _)


end
end OddSpin.Layer
