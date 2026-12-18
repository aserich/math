module
public import Selection.MarkGraph

/-! First moment of a sum over the actual marked Poisson experiment. -/
@[expose] public section
open Real MeasureTheory Selection Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace Sparse.Process

variable {X S : Type} [MeasurableSpace X] {ξ : Measure X}
    {v : X → S → ℝ} {f : X → ℝ} {L : Rate S} {b : ℝ}

def tally (f : X → ℝ) (s : Sample X) := ∑ j, f (s.2 j)
variable [IsFiniteMeasure ξ] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]

omit [MeasurableSpace X] [CompactSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] in
theorem tally_ct (hf : Continuous f) (k : ℕ) :
    Continuous (tally f ∘ inList k) :=
  continuous_finsetSum (Finset.univ : Finset (Fin k)) fun i _ => hf.comp (continuous_apply i)

omit [CompactSpace X] in
theorem tally_measurable (hf : Continuous f) : Measurable (tally f) :=
  measurable_sample fun k => (tally_ct hf k).measurable

theorem integral_tally (hf : Continuous f) (k : ℕ) :
    (∫ xs, (∑ i, f (xs i)) ∂Measure.pi (fun _ : Fin (k+1) => ξ)) =
      (k+1:ℝ) * ξ.real Set.univ ^ k * ∫ x, f x ∂ξ := by
  induction k with
  | zero =>
    rw [integral_cons 0 (fun xs => ∑ i, f (xs i)) (tally_ct hf 1)]
    simp [integral_const, Measure.real_def]
  | succ k ih =>
    rw [integral_cons _ (fun xs => ∑ i, f (xs i)) (tally_ct hf _)]
    have he (x : X) :
        (∫ xs, ∑ i, f (consWord (k+1) (x,xs) i) ∂Measure.pi (fun _ : Fin (k+1) => ξ)) =
        f x * ξ.real Set.univ ^ (k+1) + ((k+1:ℝ) * ξ.real Set.univ ^ k * ∫ y, f y ∂ξ) := by
      simp only [consWord]
      simp_rw [Fin.sum_univ_succ (n:=k+1),Fin.cons_zero, Fin.cons_succ]
      rw [integral_add (g:=fun xs : Fin (k+1) → X => ∑ i, f (xs i)) (integrable_const _) ((tally_ct hf (k+1)).integrable_of_hasCompactSupport
        (.of_compactSpace _)),ih,integral_const, Measure.real_def,Measure.pi_univ]
      simp [Measure.real_def,mul_comm]
    conv_lhs => arg 2; ext x; exact he x
    rw [integral_add ((hf.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _)
      (integrable_const _),integral_const,integral_mul_const,smul_eq_mul,Nat.cast_succ]
    ring

theorem tally_series (hf : Continuous f) :
    HasSum (fun k => ∫ s, tally f s ∂term ξ k) (∫ x, f x ∂ξ) := by
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one]
  have h (k : ℕ) : (∫ s, tally f s ∂term ξ k) =
      exp (-ξ.real Set.univ) / (k.factorial : ℝ) *
        (∫ xs, (∑ i, f (xs i)) ∂Measure.pi (fun _ : Fin k => ξ)) := by
    rw [term,integral_smul_measure,integral_map (inList_measurable k).aemeasurable
      (tally_measurable hf).aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity)]
    rfl
  simp_rw [h]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,integral_zero,mul_zero,sub_zero]
  have hs := ((exp_series (ξ.real Set.univ)).mul_left
    (exp (-ξ.real Set.univ))).mul_right (∫ x, f x ∂ξ)
  rw [← exp_add,neg_add_cancel,exp_zero,one_mul] at hs
  refine hs.congr_fun fun k => ?_
  rw [integral_tally hf, Nat.factorial_succ]
  push_cast
  field_simp

theorem campbell (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    Integrable (tally f) (poisson ξ) ∧ (∫ s, tally f s ∂poisson ξ) = ∫ x, f x ∂ξ := by
  have ht := tally_series (ξ:=ξ) hf
  have hi : Integrable (tally f) (poisson ξ) := by
    apply integrable_sum_measure
    · intro k
      unfold term
      apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
      rw [integrable_map_measure (tally_measurable hf).aestronglyMeasurable
        (inList_measurable k).aemeasurable]
      exact (tally_ct hf k).integrable_of_hasCompactSupport (.of_compactSpace _)
    · apply ht.summable.congr
      intro k
      have ha (s : Sample X) : 0 ≤ tally f s := sum_nonneg fun _ _ => hn _
      simp only [Real.norm_eq_abs,abs_of_nonneg (ha _)]
  exact ⟨hi,(integral_sum_measure (μ:=term ξ) hi).trans ht.tsum_eq⟩

theorem tally_mixture [Fintype S] (r : Realizes ξ v L) (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (p : Selection.Dist S) :
    Integrable (tally f) (mixture p ξ v) ∧
    (∫ s, tally f s ∂mixture p ξ v) = p.E (fun i => ∫ x, f x * v x i ∂ξ) := by
  have h (i : S) := by
    have := r.signal_finite i
    exact campbell (ξ:= tiltMeasure ξ fun x => v x i) hf hn
  have h' (i : S) (_ : i ∈ univ) := (h i).1.smul_measure (c:=ENNReal.ofReal (p i))
    ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr h', ?_⟩
  rw [mixture,integral_finsetSum_measure h']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, (h i).2,ENNReal.toReal_ofReal (p.nn i), smul_eq_mul,tiltMeasure,
    integral_withDensity_eq_integral_toReal_smul
      ((show Continuous fun x => v x i from (continuous_apply i).comp r.ct).measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (r.nn x i), mul_comm]

end Sparse.Process
