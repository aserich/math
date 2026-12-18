module
public import Selection.MarkMoments

/-! Variance and first absolute moment of the unclipped log marginal likelihood. -/
@[expose] public section
open Real MeasureTheory Selection Finset Filter Topology
noncomputable section
namespace Sparse.Process

variable {X Q : Type} [MeasurableSpace X] {ξ : Measure X} {v : X → Q → ℝ}
    {L : Rate Q} {a b T M t : ℝ} {n k : ℕ} {W : (Fin k → Q) → ℝ}

section Algebra
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {f : Y → ℝ}

theorem centered (hi : Integrable f μ) (hs : Integrable (fun y => f y^2) μ) (c : ℝ) :
    Integrable (fun y => (f y - c)^2) μ ∧
    (∫ y, (f y - c)^2 ∂μ) = (∫ y, f y^2 ∂μ) - 2 * c * (∫ y, f y ∂μ) + c^2 := by
  have he : (fun y => (f y - c)^2) = fun y => f y^2 - 2*c*f y + c^2 :=
    funext fun _ => by ring
  rw [he]
  refine ⟨(hs.sub (hi.const_mul _)).add (integrable_const _),?_⟩
  rw [integral_add (f:=fun y => f y^2 - 2*c*f y) (hs.sub (hi.const_mul _)) (integrable_const _),
    integral_sub hs (hi.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]

theorem square_mean_le (hi : Integrable f μ) (hs : Integrable (fun y => f y^2) μ) :
    (∫ y, |f y| ∂μ)^2 ≤ ∫ y, f y^2 ∂μ := by
  have h := (centered hi.abs (show Integrable (fun y => |f y|^2) μ by simp [hs])
    (∫ y, |f y| ∂μ)).2
  have hh : 0 ≤ ∫ y, (|f y| - (∫ y, |f y| ∂μ))^2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  rw [h] at hh
  simp only [sq_abs] at hh
  linarith

theorem scaled [NeZero n] {C : ℝ} (hC : 0 ≤ C) (hi : Integrable f μ)
    (hs : Integrable (fun y => f y^2) μ)
    (hh : (∫ y, f y^2 ∂μ) ≤ (∫ y, f y ∂μ)^2 + n * C) :
    (∫ y, (f y/n - (∫ x, f x/n ∂μ))^2 ∂μ) ≤ C/n ∧
    (∫ y, |f y/n - (∫ x, f x/n ∂μ)| ∂μ) ≤ √C/√n := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hi' := hi.div_const (n:ℝ)
  have hs' : Integrable (fun y => (f y/n)^2) μ := by
    simp_rw [div_pow]
    exact hs.div_const _
  obtain ⟨h,e⟩ := centered hi' hs' (∫ x, f x/n ∂μ)
  suffices hv : (∫ y, (f y/n - (∫ x, f x/n ∂μ))^2 ∂μ) ≤ C/n by
    refine ⟨hv,?_⟩
    rw [← Real.sqrt_div hC]
    apply Real.le_sqrt_of_sq_le
    exact (square_mean_le (hi'.sub (integrable_const _)) h).trans hv
  · rw [e]
    simp_rw [div_pow,integral_div]
    field_simp
    linarith
end Algebra


variable [IsFiniteMeasure ξ] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] [Fintype Q]

def varianceConstant (a b T M : ℝ) (k : ℕ) :=
  logJump a b ^ 2 * (2*b*(T+M)+b^2*(k*T+M)^2)

def logPerSite (p : Selection.Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ)
    (L : Rate Q) (v : X → Q → ℝ) (n : ℕ) (s : Sample (Marks X n k)) :=
  log (density (iid p n) (full n W t L) (multipliers W v) s) / n

/-- Equation (19), including the constant and the untruncated first absolute moment. -/
theorem variance_bound [NeZero n] (r : Realizes ξ v L) (hl : Marked L a b) (ha : 0 < a)
    (hw : ∀ i, W i ∈ Set.Icc a b) (ht : t ∈ Set.Icc 0 T) (hm : mass L ≤ M)
    (p : Selection.Dist Q) :
    let Z := logPerSite p W t L v n
    let P := data p W t ξ v n
    let C := varianceConstant a b T M k
    (∫ y, (Z y - (∫ x, Z x ∂P))^2 ∂P) ≤ C/n ∧
    (∫ y, |Z y - (∫ x, Z x ∂P)| ∂P) ≤ √C/√n := by
  have hw' : ∀ i, W i ∈ Set.Icc 0 b := fun i => ⟨ha.le.trans (hw i).1,(hw i).2⟩
  have R := r.model n (show 0 ≤ W from fun z => (hw' z).1) ht.1
  have H := full_marked (n:=n) hl hw ht.1
  have hI : InfluenceBound (full n W t L) (b * (k*T + M)) := by
    intro z i x
    exact (full_influence hl.toValid hw' ht.1 z i x).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht.2 (by positivity)) hm)
        hl.nn)
  have := R.planted_prob H.toValid (iid p n)
  have hC : 0 ≤ varianceConstant a b T M k := by
    have := ht.1.trans ht.2
    have := hl.mass_nn.trans hm
    have := hl.nn
    unfold varianceConstant
    positivity
  obtain ⟨_,hi,he⟩ := Proposals.log_likelihood R H.toValid (iid p n)
  apply scaled (n:=n) hC hi (R.square H.toValid (iid p n))
  rw [he]
  obtain ⟨hx,hy⟩ := R.truncated_limits H.toValid (iid p n)
  apply le_of_tendsto_of_tendsto' hy ((hx.pow 2).add_const _)
  intro j
  apply (H.clip_variance ha p hI (cutoff_ge j)).trans
  have hM : mass (full n W t L) ≤ n * (T + M) := by
    rw [full_mass]
    exact mul_le_mul_of_nonneg_left (add_le_add ht.2 hm) (by positivity)
  have hd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hl.nn)
    (show 0 ≤ 2*(logJump a b)^2 by positivity)
  unfold varianceConstant
  linarith
end Sparse.Process
