module
public import Selection.Campbell
public import Selection.Failures

/-! Bernoulli marks on every proposal. Keep both lists, with the original locations. -/
@[expose] public section
open Real MeasureTheory Selection Finset Filter Topology Sparse.Process
open scoped ENNReal
noncomputable section
namespace Sparse.Proposals
variable {X S : Type} [MeasurableSpace X] {ξ : Measure X}
    {v : X → S → ℝ} {L : Rate S} {b n : ℝ}

/-- Left = success, right = failure. -/
def reference (ξ : Measure X) (n : ℝ) : Measure (X ⊕ X) :=
  ξ.map Sum.inl + ENNReal.ofReal (n-1) • ξ.map Sum.inr
def responseRatio (n : ℝ) (v : X → S → ℝ) := Sum.elim v (reject n ∘ v)
def isFailure : X ⊕ X → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
def factor (n : ℝ) (v : X → S → ℝ) : X ⊕ X → S → ℝ :=
  Sum.elim v (fun x i => 1 - v x i / n)

def recorded [Fintype S] (p : Selection.Dist S) (ξ : Measure X) (n : ℝ) (v : X → S → ℝ) :=
  mixture p (reference ξ n) (responseRatio n v)

variable [IsFiniteMeasure ξ] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]

local instance : OpensMeasurableSpace (X ⊕ X) :=
  opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ h =>
    measurableSet_sum_iff.mpr ⟨(h.preimage continuous_inl).measurableSet,
      (h.preimage continuous_inr).measurableSet⟩

instance finite_reference : IsFiniteMeasure (reference ξ n) := by
  have := Measure.smul_finite (ξ.map (Sum.inr : X → X ⊕ X))
    (ENNReal.ofReal_ne_top (r:=n-1))
  unfold reference
  infer_instance

omit [SecondCountableTopology X] in
theorem integral_reference {g : X ⊕ X → ℝ} (hg : Continuous g) (hn : 1 ≤ n) :
    (∫ x, g x ∂reference ξ n) = (∫ x, g (.inl x) ∂ξ) + (n-1)*(∫ x, g (.inr x) ∂ξ) := by
  have h {μ : Measure (X ⊕ X)} [IsFiniteMeasure μ] : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have := Measure.smul_finite (ξ.map (Sum.inr : X → X ⊕ X))
    (ENNReal.ofReal_ne_top (r:=n-1))
  rw [reference,integral_add_measure h h,integral_smul_measure, ENNReal.toReal_ofReal
    (sub_nonneg.mpr hn), smul_eq_mul, integral_map measurable_inl.aemeasurable
    hg.aestronglyMeasurable,integral_map measurable_inr.aemeasurable hg.aestronglyMeasurable]

omit [IsFiniteMeasure ξ] [CompactSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
theorem ratio_ct (r : Realizes ξ v L) (n : ℝ) : Continuous (responseRatio n v) :=
  r.ct.sumElim ((reject_ct n).comp r.ct)

omit [SecondCountableTopology X] in
theorem split (r : Realizes ξ v L) (hv : ∀ x, v x ∈ box S 0 b) (hn : 2 ≤ n) (ht : b < n) :
    Realizes (reference ξ n) (responseRatio n v) (L + failures n L) := by
  refine ⟨ratio_ct r n, ?_, ?_⟩
  · rintro (x|x)
    · exact r.nn x
    · exact box_nn (reject_range hn ht (hv x))
  intro f hf
  rw [integral_reference (g:=fun x => f (responseRatio n v x))
      (hf.comp (ratio_ct r n)) (by linarith),Pi.add_apply,failures,Pi.smul_apply,
      smul_eq_mul,push,r.integral f hf,
      r.integral (fun x => f (reject n x)) (hf.comp (reject_ct n))]
  rfl

omit [SecondCountableTopology X] in
theorem individual_failure (r : Realizes ξ v L) (hl : Regular L)
    (hn : 1 < n) (i : S) :
    (∫ y, isFailure y * responseRatio n v y i ∂reference ξ n) =
    n * mass L - L (fun x => x i) := by
  have hct : Continuous (@isFailure X) := continuous_const.sumElim continuous_const
  rw [integral_reference (g:=fun y => isFailure y * responseRatio n v y i)
    (hct.mul ((continuous_apply i).comp (ratio_ct r n))) hn.le]
  simp only [isFailure,responseRatio,Sum.elim_inl,Sum.elim_inr,zero_mul,integral_zero,
    zero_add,one_mul,Function.comp_apply]
  have hc : Continuous (fun w : S → ℝ => reject n w i) :=
    (continuous_apply i).comp (reject_ct n)
  rw [← r.integral (fun x => reject n x i) hc,← hl.left _ hc]
  have he : (fun x : S → ℝ => (n-1) * reject n x i) = (fun x => n - x i) :=
    funext fun x => mul_div_cancel₀ _ (sub_pos.mpr hn).ne'
  rw [he,hl.sub continuous_const (continuous_apply i),hl.const]

variable [Fintype S]
theorem expected_failures (r : Realizes ξ v L) (hl : Regular L) (hv : ∀ x, v x ∈ box S 0 b)
    (hn : 2 ≤ n) (ht : b < n) (p : Selection.Dist S) :
    Integrable (tally isFailure) (recorded p ξ n v) ∧
    (∫ s, tally isFailure s ∂recorded p ξ n v) = n * mass L - p.E (fun i => L fun w => w i) := by
  have hc : Continuous (@isFailure X) := continuous_const.sumElim continuous_const
  have hnn : ∀ x : X ⊕ X, 0 ≤ isFailure x := by rintro (_|_) <;> simp [isFailure]
  obtain ⟨hi,he⟩ := tally_mixture (split r hv hn ht) hc hnn p
  refine ⟨hi,he.trans ?_⟩
  simp_rw [individual_failure r hl (show 1 < n by linarith)]
  rw [p.sub,p.const]


theorem log_likelihood (r : Realizes ξ v L) (hl : Valid L b) (p : Selection.Dist S) :
    let z := fun y => total (weights L v p y)
    (∀ᵐ y ∂mixture p ξ v, z y ≠ 0) ∧ Integrable (fun y => log (z y)) (mixture p ξ v) ∧
    (∫ y, log (z y) ∂mixture p ξ v) = cost p L := by
  intro z
  have hm : Measurable z := r.measurable p total_ct
  have ht : ∀ᵐ y ∂poisson ξ, ENNReal.ofReal (z y) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he (y) : (ENNReal.ofReal (z y)).toReal = z y :=
    ENNReal.toReal_ofReal (total_nn (r.nonnegative p.nn y))
  rw [r.marginal hl.toRegular p,tiltMeasure]
  refine ⟨(ae_withDensity_iff hm.ennreal_ofReal).mpr ?_,
    (integrable_withDensity_iff hm.ennreal_ofReal ht).mpr ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun y hy hz => hy (by rw [hz, ENNReal.ofReal_zero])
  · apply (r.integrable hl growth_score p).congr
    exact Filter.Eventually.of_forall fun y => by dsimp only; rw [he,mul_comm]; rfl
  · change (∫ y, log (z y) ∂(poisson ξ).withDensity (fun y => ENNReal.ofReal (z y))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal ht]
    simp_rw [he,smul_eq_mul]
    exact r.observe_eq hl growth_score p

def partition (p : Selection.Dist S) (n : ℝ) (v : X → S → ℝ) (s : Sample (X ⊕ X)) :=
  p.E (fun i => ∏ j, factor n v (s.2 j) i)

def shift (n : ℝ) : X ⊕ X → ℝ := Sum.elim (fun _ => 1) (fun _ => 1-1/n)

omit [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] in
theorem log_partition (p : Selection.Dist S) (hl : Regular L) (hn : 1 < n)
    (s : Sample (X ⊕ X))
    (hz : total (weights (L + failures n L) (responseRatio n v) p s) ≠ 0) :
    log (partition p n v s) =
      log (total (weights (L + failures n L) (responseRatio n v) p s)) +
      tally isFailure s * log (1-1/n) := by
  have hr : 0 < 1-1/n := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < n)).mpr (by linarith))
  have hs (x : X ⊕ X) : shift n x ≠ 0 := by
    cases x
    · exact one_ne_zero
    · exact hr.ne'
  have he (x : X ⊕ X) (i : S) : factor n v x i = responseRatio n v x i * shift n x := by
    cases x with
    | inl x => simp [factor,responseRatio,shift]
    | inr x =>
      exact ((congrArg (· * (1-1/n)) (failure_ratio hn (v x i))).symm.trans
        (div_mul_cancel₀ _ hr.ne')).symm
  have hp : partition p n v s = total (weights (L+failures n L) (responseRatio n v) p s) *
      ∏ j, shift n (s.2 j) := by
    simp only [partition,Selection.Dist.E,total,weights,cancellation hl hn,mul_one,Pi.mul_apply,
      word,sum_mul,he,prod_mul_distrib,mul_assoc,Function.comp_apply]
  have hc (x : X ⊕ X) : log (shift n x) = isFailure x * log (1-1/n) := by
    cases x <;> simp [shift,isFailure]
  rw [hp,log_mul hz (prod_ne_zero_iff.mpr (fun _ _ => hs _)), Real.log_prod (fun _ _ => hs _),
    tally,Finset.sum_mul]
  simp_rw [hc]

theorem finite_comparison (r : Realizes ξ v L) (hl : Valid L b) (hv : ∀ x, v x ∈ box S 0 b)
    (hn : 2 ≤ n) (ht : b < n) (p : Selection.Dist S) :
    (∫ y, log (partition p n v y) ∂recorded p ξ n v) =
      cost p (L + failures n L) +
      (n * mass L - p.E (fun i => L fun w => w i)) * log (1-1/n) := by
  have hl' := (hl.widen (le_max_left b 2)).plus
    ((failures_valid hl hn ht).widen (le_max_right b 2))
  obtain ⟨hz,hi,he⟩ := log_likelihood (split r hv hn ht) hl' p
  obtain ⟨hc,hm⟩ := expected_failures r hl.toRegular hv hn ht p
  refine (integral_congr_ae (hz.mono fun y hy => log_partition p hl.toRegular
    (show 1 < n by linarith) y hy)).trans ?_
  unfold recorded at hm
  rw [integral_add hi (hc.mul_const _),he,integral_mul_const,hm]

end Sparse.Proposals
