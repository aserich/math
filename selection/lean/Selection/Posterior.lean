module
public import Selection.Batch
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

theorem ct_bounded {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0,le_max_right _ _,fun x => (Real.norm_eq_abs _).symm.trans_le
    ((h x (Set.mem_univ _)).trans (le_max_left _ _))⟩

variable {S : Type} [Fintype S] {u v : S → ℝ} {p q : Dist S}

omit [Fintype S] in
theorem cone_nn (u : S → ℝ) : 0 ≤ cone u := fun _ => le_max_right _ _

omit [Fintype S] in
theorem cone_eq (hu : 0 ≤ u) : cone u = u :=
  funext fun i => max_eq_left (hu i)

omit [Fintype S] in
theorem cone_ct : Continuous (cone (S := S)) :=
  continuous_pi fun i => (continuous_apply i).max continuous_const

theorem total_ct : Continuous (total (S := S)) :=
  continuous_finsetSum _ fun i _ => continuous_apply i

theorem score_ct : Continuous (score (S := S)) := Real.continuous_mul_log.comp total_ct

theorem phi_ct : Continuous phi :=
  (Real.continuous_mul_log.sub continuous_id).add continuous_const

theorem total_nn (hu : 0 ≤ u) : 0 ≤ total u := sum_nonneg fun i _ => hu i

theorem le_total (hu : 0 ≤ u) (i : S) : u i ≤ total u :=
  single_le_sum (f := u) (fun j _ => hu j) (mem_univ i)

theorem zero_of_total (hu : 0 ≤ u) (h : total u = 0) : u = 0 :=
  le_antisymm (fun i => (le_total hu i).trans_eq h) hu

theorem total_add (u v : S → ℝ) : total (u+v) = total u + total v := by
  simp only [total,Pi.add_apply,sum_add_distrib]

theorem total_scale (t : ℝ) (u : S → ℝ) : total (t • u) = t * total u := by
  simp only [total,Pi.smul_apply,smul_eq_mul,mul_sum]

@[simp] theorem total_dist (p : Dist S) : total (p : S → ℝ) = 1 := p.one

theorem weighted_eq (p : Dist S) (f : Dist S → ℝ) (hu : 0 ≤ u) :
    weighted p f u = total u * f (posterior p u) := by rw [weighted,cone_eq hu]

theorem post_apply (p : Dist S) (hu : 0 ≤ u) (h : 0 < total u) (i : S) :
    posterior p u i = u i / total u := by
  rw [posterior,dite_eq_left ⟨h,hu⟩]
  rfl

theorem post_mul (p : Dist S) (hu : 0 ≤ u) (i : S) :
    total u * posterior p u i = u i := by
  rcases (total_nn hu).eq_or_lt with h|h
  · rw [← h, zero_mul,zero_of_total hu h.symm]
    rfl
  rw [post_apply p hu h, mul_div_cancel₀ _ h.ne']

@[simp] theorem post_dist (p q : Dist S) : posterior p q = q := by
  apply Dist.ext
  intro i
  simpa only [total_dist,one_mul] using post_mul p (u := q) (Dist.nn q) i

@[simp] theorem weighted_dist (p q : Dist S) (f : Dist S → ℝ) : weighted p f q = f q := by
  rw [weighted_eq p f (u := q) (Dist.nn q),total_dist,post_dist,one_mul]

theorem weighted_coord (p : Dist S) (hu : 0 ≤ u) (i : S) :
    weighted p (fun q => q i) u = u i := by
  rw [weighted_eq p _ hu,post_mul p hu i]

theorem post_scale (p : Dist S) (hu : 0 ≤ u) {a : ℝ} (ha : 0 < a) :
    posterior p (a • u) = posterior p u := by
  rcases (total_nn hu).eq_or_lt with h|h
  · simp only [zero_of_total hu h.symm,smul_zero]
  apply Dist.ext
  intro i
  rw [post_apply p (smul_nonneg ha.le hu) (by rw [total_scale]; positivity),
    post_apply p hu h, total_scale,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha.ne']

theorem weighted_scale (p : Dist S) (f : Dist S → ℝ) (hu : 0 ≤ u)
    {a : ℝ} (ha : 0 ≤ a) : weighted p f (a • u) = a * weighted p f u := by
  rw [weighted_eq p f (smul_nonneg ha hu),total_scale,weighted_eq p f hu,mul_assoc]
  rcases ha.eq_or_lt with h|h
  · simp [← h]
  rw [post_scale p hu h]

theorem ct_post_cone (p : Dist S) (h : 0 < total (cone u)) :
    ContinuousAt (fun v => posterior p (cone v)) u := by
  rw [ContinuousAt,tendsto_subtype_rng,tendsto_pi_nhds]
  intro i
  have hc := (total_ct.comp cone_ct).continuousAt (x := u)
  have hd := ((continuous_apply i).comp cone_ct).continuousAt.div hc h.ne'
  change Tendsto (fun x => posterior p (cone x) i) (𝓝 u) (𝓝 (posterior p (cone u) i))
  rw [post_apply p (cone_nn _) h]
  apply hd.tendsto.congr'
  filter_upwards [hc.eventually (lt_mem_nhds h)] with v hv
  exact (post_apply p (cone_nn v) hv i).symm

theorem weighted_ct (p : Dist S) {f : Dist S → ℝ} (hf : Continuous f) :
    Continuous (weighted p f) := by
  obtain ⟨C,_,hb⟩ := ct_bounded hf
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hc := (total_ct.comp cone_ct).continuousAt (x := u)
  rcases (total_nn (cone_nn u)).eq_or_lt with h|h
  · rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    simp only [weighted,← h,zero_mul,sub_zero,Real.norm_eq_abs]
    have ht : Tendsto (fun v => total (cone v) * C) (𝓝 u) (𝓝 (total (cone u) * C)) :=
      hc.tendsto.mul tendsto_const_nhds
    rw [← h,zero_mul] at ht
    refine squeeze_zero (fun _ => abs_nonneg _) (fun v => ?_) ht
    rw [abs_mul,abs_of_nonneg (total_nn (cone_nn v))]
    exact mul_le_mul_of_nonneg_left (hb _) (total_nn (cone_nn v))
  exact hc.mul (hf.continuousAt.comp (ct_post_cone p h))

end
end Selection

