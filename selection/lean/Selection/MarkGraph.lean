module
public import Selection.MarkDivergence
public import Selection.EntropyLimit

/-! The disjoint union of ordered tuples and vertex-tagged side marks. -/
@[expose] public section
open Real MeasureTheory Selection InformationTheory Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace Sparse.Process

variable {X Q : Type} [MeasurableSpace X] {ξ : Measure X}
  {v : X → Q → ℝ} {L : Rate Q} {b t : ℝ} {n k : ℕ} {W : (Fin k → Q) → ℝ}

abbrev Marks (X : Type) (n k : ℕ) := (Fin k → Fin n) ⊕ Fin n × X
def atVertex (k : ℕ) (i : Fin n) (x : X) : Marks X n k := .inr (i,x)

def intensity (ξ : Measure X) (n k : ℕ) (t : ℝ) : Measure (Marks X n k) :=
  ENNReal.ofReal (n * t / (n:ℝ)^k) •
    (∑ e : Fin k → Fin n, Measure.dirac (.inl e)) + ∑ i : Fin n, ξ.map (atVertex k i)

def multipliers (W : (Fin k → Q) → ℝ) (v : X → Q → ℝ) :
    Marks X n k → Config Q n → ℝ := Sum.elim (fun e z => W (z ∘ e)) (fun w z => v w.2 (z w.1))

variable [IsFiniteMeasure ξ]

instance finite_edges :
    IsFiniteMeasure (ENNReal.ofReal (n * t / (n:ℝ)^k) •
      (∑ e : Fin k → Fin n, Measure.dirac (.inl e : Marks X n k))) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

instance measurable_marks [TopologicalSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] : OpensMeasurableSpace (Marks X n k) :=
  opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ h =>
    measurableSet_sum_iff.mpr ⟨(h.preimage continuous_inl).measurableSet,
      (h.preimage continuous_inr).measurableSet⟩

instance finite_intensity : IsFiniteMeasure (intensity ξ n k t) := by
  unfold intensity
  infer_instance

variable [Fintype Q] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X]
omit [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] [MeasurableSpace X] [Fintype Q] in
theorem mult_ct (W : (Fin k → Q) → ℝ) (hv : Continuous v) :
    Continuous (multipliers (n := n) W v) := by
  apply Continuous.sumElim (continuous_of_discreteTopology)
  apply continuous_pi
  intro z
  exact continuous_prod_of_discrete_left.mpr fun i => (continuous_apply (z i)).comp hv

omit [Fintype Q] in
theorem Realizes.model (r : Realizes ξ v L) (n : ℕ) (hw : 0 ≤ W) (ht : 0 ≤ t) :
    Realizes (intensity ξ n k t) (multipliers W v) (full n W t L) := by
  have hc := mult_ct (n:=n) W r.ct
  refine ⟨hc, ?_, ?_⟩
  · rintro (e|⟨i,x⟩) z
    · exact hw _
    · exact r.nn x (z i)
  intro f hf
  have hi {μ : Measure (Marks X n k)} [IsFiniteMeasure μ] :
      Integrable (fun y => f (multipliers W v y)) μ :=
    (hf.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [full,Pi.add_apply,sites_apply,graphRate,Fintype.card_fin,intensity,integral_add_measure hi hi,
    integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),
    integral_finsetSum_measure (fun _ _ => hi),integral_finsetSum_measure (fun _ _ => hi)]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun e _ => (integral_dirac' (fun y : Marks X n k => f (multipliers W v y)) (.inl e) (hf.comp hc).stronglyMeasurable).symm
  · refine Finset.sum_congr rfl fun i _ => ?_
    have ha : Measurable (atVertex (X:=X) k i) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    rw [r.integral (fun x => f (liftSite i x)) (hf.comp (liftSite_ct i)),
      integral_map (f:=fun y => f (multipliers W v y)) ha.aemeasurable
      (hf.comp hc).aestronglyMeasurable]
    rfl

theorem known_full (p : Selection.Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (L : Rate Q) (n : ℕ) :
    known (iid p n) (full n W t L) =
      known (iid p n) (graphRate W t) + n * known p L := by
  simp only [known,full,Pi.add_apply,sites_apply,Selection.Dist.add,Selection.Dist.sum]
  congr 1
  simp only [liftSite]
  have e (i : Fin n) :
      (iid p n).E (fun z => L (fun v => phi (v (z i)))) = known p L := by
    rw [← marg_E (iid p n) i (fun c => L (fun v => phi (v c))),iid_marg]
    rfl
  simp_rw [e]
  simp [known]

def data (p : Selection.Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ)
    (ξ : Measure X) (v : X → Q → ℝ) (n : ℕ) :=
  mixture (iid p n) (intensity ξ n k t) (multipliers W v)

/-- Conditional entropy in the actual experiment, with tuples and tagged marks. -/
def residual (p : Selection.Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ)
    (ξ : Measure X) (v : X → Q → ℝ) (L : Rate Q) (n : ℕ) :=
  ∫ s, entropy (posterior (iid p n) (weights (full n W t L) (multipliers W v) (iid p n) s))
    ∂data p W t ξ v n


theorem Realizes.limits (r : Realizes ξ v L) (hl : Valid L b)
    (hw : ∀ z, W z ∈ Set.Icc 0 b) (p : Selection.Dist Q) (ht : 0 ≤ t)
    {c : ℝ} (hc : Tendsto (fun n => free p n W t L / n) atTop (𝓝 c)) :
    Tendsto (fun n => (klDiv (data p W t ξ v n) (poisson (intensity ξ n k t))).toReal / n)
      atTop (𝓝 c) ∧
    Tendsto (fun n => (entropy (iid p n) - residual p W t ξ v L n) / n)
      atTop (𝓝 (t * truth p W + known p L - c)) := by
  have hw' : 0 ≤ W := fun z => (hw z).1
  constructor
  · apply hc.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : NeZero n := ⟨hn.ne'⟩
    have hr := full_valid (n:=n) hl hw ht
    dsimp only [data]
    rw [(r.model n hw' ht).divergence hr, ENNReal.toReal_ofReal (hr.cost_nn _)]
    rfl
  · apply (((known_limit p hw' t).add_const (known p L)).sub hc).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : NeZero n := ⟨hn.ne'⟩
    have hr := full_valid (n:=n) hl hw ht
    dsimp only [residual,data,free]
    rw [(r.model n hw' ht).entropy_chain hr, (r.model n hw' ht).divergence hr,
      ENNReal.toReal_ofReal (hr.cost_nn _),known_full,sub_div,add_div,
      mul_div_cancel_left₀ _ (show (n:ℝ) ≠ 0 by positivity)]

end Sparse.Process
