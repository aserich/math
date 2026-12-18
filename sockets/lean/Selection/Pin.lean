module
public import Selection.Empirical

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {L : Rate S} {a b : ℝ} {p q : Dist S} {f : S → ℝ}

def moment (f : S → ℝ) (p : Dist S) := (p.E f)^2

def covariance (p : Dist S) (f g : S → ℝ) :=
  p.E (fun i => f i * g i) - p.E f * p.E g

theorem E_p_ct (f : S → ℝ) : Continuous fun p : Dist S => p.E f :=
  Dist.continuous_E continuous_id (fun _ => continuous_const)

theorem moment_ct (f : S → ℝ) : Continuous (moment f) := (E_p_ct f).pow _

theorem moment_c (f : S → ℝ) : CTest (moment f) := by
  refine ⟨moment_ct f,?_⟩
  intro p q r a b ha hb he h
  unfold moment
  rw [h.average]
  have hi : a * p.E f ^ 2 + b * q.E f ^ 2 - (a * p.E f + b * q.E f)^2 =
      a*b * (p.E f - q.E f)^2 := by
    have hh : b = 1-a := by linarith
    rw [hh]
    ring
  exact sub_nonneg.mp (hi.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

theorem Bary.linear {μ : Trial S} (h : Bary p μ) (f : S → ℝ) :
    av μ (fun q => q.E f) = p.E f := by
  unfold Dist.E
  rw [(av_reg μ).sum univ (f := fun i q => q i * f i)
    fun i _ => (Dist.continuous_apply i).mul continuous_const]
  exact sum_congr rfl fun i _ => by rw [av_right,h i]

def surprise (p : Dist S) (f : S → ℝ) (q : Dist S) := (q.E f - p.E f)^2

theorem surprise_ct (p : Dist S) (f : S → ℝ) : Continuous (surprise p f) :=
  ((E_p_ct f).sub continuous_const).pow _

theorem moment_decomp {μ : Trial S} (h : Bary p μ) (f : S → ℝ) :
    av μ (moment f) - moment f p = av μ (surprise p f) := by
  have he : surprise p f =
      fun q => moment f q - 2*p.E f*q.E f + (p.E f)^2 := by
    ext q
    unfold surprise moment
    ring
  have hg : Continuous fun q : Dist S => 2*p.E f*q.E f := continuous_const.mul (E_p_ct f)
  rw [he,av_add μ (f := fun q => moment f q - 2*p.E f*q.E f)
    ((moment_ct f).sub hg) continuous_const,av_const,av_sub μ (moment_ct f) hg,
    av_left,h.linear]
  change av μ (moment f) - (p.E f)^2 = _
  ring

theorem weighted_nonneg {g : Dist S → ℝ} (p : Dist S) (h : ∀ q, 0 ≤ g q) (u : S → ℝ) :
    0 ≤ weighted p g u := mul_nonneg (total_nn (cone_nn _)) (h _)

theorem Valid.single_event (r : Valid L b) (p : Dist S) {g : Dist S → ℝ}
    (hg : Continuous g) (hn : ∀ q, 0 ≤ g q) :
    exp (-mass L) * L (fun v => weighted p g ((p : S → ℝ) * drift L * v)) ≤
      av (update p L) g := by
  rw [r.update_test p hg,observe,evolve]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have ht := growth_weighted p hg
  let u := (p : S → ℝ) * drift L
  have h (n : ℕ) : 0 ≤ series L (weighted p g) u n :=
    div_nonneg (((r.batch_reg n).toRules.zero).symm.trans_le
      (Supports.le (Supports.batch_s r.supp r.toRegular n) (r.batch_reg n).toRules
        continuous_const (ht.ct.comp (continuous_const.mul (word_ct n))) fun _ _ =>
          weighted_nonneg _ hn _)) (by positivity)
  have he := (r.series_sm ht u).le_tsum 1 (fun n _ => h n)
  simpa only [series,steps_one,Nat.factorial_one,Nat.cast_one,div_one,u] using he

theorem weighted_surprise (p : Dist S) (f : S → ℝ) {v : S → ℝ}
    (hv : 0 ≤ v) (hp : 0 < p.E v) :
    weighted p (surprise p f) ((p : S → ℝ) * v) = (covariance p f v)^2 / p.E v := by
  let u := (p : S → ℝ) * v
  have he : total u = p.E v := rfl
  have hu : 0 ≤ u := mul_nonneg (show (0:S → ℝ) ≤ p from p.nn) hv
  have hh : total u * (posterior p u).E f = p.E (fun i => f i * v i) := by
    unfold Dist.E
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,post_mul p hu]
    change p i * v i * f i = _
    ring
  have hg : (posterior p u).E f - p.E f = covariance p f v / p.E v := by
    rw [eq_div_iff hp.ne',covariance,sub_mul,mul_comm _ (p.E v),← he,hh]
  rw [weighted_eq _ _ hu,surprise,hg,he,div_pow]
  field_simp

end
end Selection

