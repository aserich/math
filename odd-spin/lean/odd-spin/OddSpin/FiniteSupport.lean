module
public import OddSpin.AtomicLaw
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Approximation by finite laws at both levels -/
open Set
variable {X Y : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

lemma encode_simple (μ : Measure X) [IsProbabilityMeasure μ] (v : SimpleFunc X Y) :
    ∃ P : Law Y, ∀ f, P.avg f = ∫ x, f (v x) ∂μ := by
  classical
  let w (y : Y) := μ.real (v ⁻¹' {y})
  let S := v.range.filter (fun y => 0 < w y)
  have eq (f : Y → ℝ) : ∑ y ∈ S, w y * f y = ∫ x, f (v x) ∂μ := by
    have he (x) : f (v x) =
        ∑ y ∈ v.range, (v ⁻¹' {y} : Set X).indicator (fun _ => f y) x := by
      simp [Set.indicator]
    conv_rhs => arg 2; ext x; rw [he x]
    rw [integral_finsetSum (f:=fun y => (v ⁻¹' {y} : Set X).indicator (fun _ => f y)) _
      (fun i _ => (integrable_const _).indicator (v.measurableSet_preimage _))]
    simp only [integral_indicator (v.measurableSet_preimage _),setIntegral_const,smul_eq_mul]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y hy h
    have hn : 0 ≤ w y := measureReal_nonneg
    have hz := hn.antisymm (le_of_not_gt fun h' => h (Finset.mem_filter.mpr ⟨hy,h'⟩))
    change w y * _ = _
    rw [←hz,zero_mul]
  have h : ∑ y ∈ S, w y = 1 := by simpa using eq (fun _ => 1)
  have hn : 0 < S.card := by
    by_contra! he
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero he)] at h
  have hs (g : Y → ℝ) : ∑ i, g (S.equivFin.symm i) = ∑ y ∈ S, g y :=
    (S.equivFin.symm.sum_comp (fun y => g y.val)).trans (Finset.sum_attach _ _)
  refine ⟨⟨S.card,hn,fun i => w (S.equivFin.symm i),
    fun i => (Finset.mem_filter.mp (S.equivFin.symm i).prop).2,(hs w).trans h,
    fun i => S.equivFin.symm i⟩,fun f => ?_⟩
  exact (hs (fun y => w y*f y)).trans (eq f)

def toPM (v : Law X) : ProbabilityMeasure X :=
  draw v.w (fun i => (v.pos i).le) v.total v.val

lemma toPM_int [MeasurableSingletonClass X] (v : Law X) (f : X → ℝ) :
    (∫ x, f x ∂(toPM v).toMeasure) = v.avg f := draw_int .. 

variable [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]

lemma finite_support (P : ProbabilityMeasure X) :
    ∃ v : ℕ → Law X, Tendsto (fun i => toPM (v i)) atTop (𝓝 P) := by
  have h : StronglyMeasurable (id : X → X) := measurable_id.stronglyMeasurable
  choose v hv using fun n => encode_simple P.toMeasure (h.approx n)
  refine ⟨v,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_⟩
  simp only [toPM_int,hv]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (h.approx n).measurable).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => f.norm_coe_le_norm _)
    (Eventually.of_forall fun x => (f.continuous.tendsto x).comp (h.tendsto_approx x))



def direct (P : Law (Law Val)) : Directing := toPM (P.map toPM)

lemma approximate_direct (z : Directing) :
    ∃ P : ℕ → Law (Law Val), Tendsto (fun n => direct (P n)) atTop (𝓝 z) := by
  let s := Set.range direct
  suffices z ∈ closure s by
    obtain ⟨u,h,ht⟩ := mem_closure_iff_seq_limit.mp this
    choose P hP using h
    exact ⟨P,(show (fun n => direct (P n)) = u from funext hP).symm ▸ ht⟩
  obtain ⟨Q,hQ⟩ := finite_support z
  apply isClosed_closure.mem_of_tendsto hQ
  refine Eventually.of_forall fun n => ?_
  choose g hg using fun i => finite_support ((Q n).val i)
  let P (j : ℕ) : Law (Law Val) := ⟨(Q n).n,(Q n).positive,(Q n).w,
    (Q n).pos,(Q n).total,fun i => g i j⟩
  refine mem_closure_of_tendsto (s:=s) (f := fun j => direct (P j)) (b:=atTop) ?_ (Eventually.of_forall fun j => ⟨P j,rfl⟩)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [direct,toPM_int,Law.map_avg]
  simp only [Law.avg,P]
  exact tendsto_finsetSum _ fun i _ =>
    (tendsto_const_nhds (x:=(Q n).w i)).mul ((f.continuous.tendsto _).comp (hg i))

end
end OddSpin.Layer
