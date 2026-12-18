module
public import Dilute.Binary
public import Dilute.Model

@[expose] public section
namespace Selection.Dilute
open Real Finset MeasureTheory Filter Topology
noncomputable section

def D (p : Dist Bool) := entropy prior - entropy p

theorem D_ct : Continuous D := continuous_const.sub entropy_ct

theorem D_formula (p : Dist Bool) : D p = binary (mag p) := by
  have he (y : Bool) : 1/2 * phi (2*p y) =
      p y * log (p y) - p y * log (1/2) - p y + 1/2 := by
    by_cases h : p y = 0
    · simp [phi,h]
    rw [phi,log_mul (by norm_num) h,one_div,log_inv]
    ring
  have h : D p = prior.E (fun y => phi (2*p y)) := by
    have hp : prior.E (fun y => log (prior y)) = log (1/2) := by
      simp only [fair,Dist.const]
    rw [D,entropy,hp,entropy]
    simp only [Dist.E,fair,he,sum_add_distrib,sum_sub_distrib,
      ← sum_mul,p.one,sum_const,card_univ,Fintype.card_bool]
    norm_num
    ring
  rw [h,binary,show 1+mag p = 2*p true by unfold mag; linarith [total_one p],
    show 1-mag p = 2*p false by unfold mag; linarith [total_one p]]
  simp only [Dist.E,Fintype.sum_bool,fair]
  ring

theorem D_nn (p : Dist Bool) : 0 ≤ D p := by
  have h := abs_le.mp (mag_mem p)
  rw [D_formula,binary]
  exact div_nonneg (add_nonneg (phi_nn (by linarith [h.1])) (phi_nn (by linarith [h.2]))) (by norm_num)

variable {a t : ℝ}

theorem incoming_bound (ha : |a| ≤ 1) (ht : 0 ≤ t) (μ : Trial Bool) :
    known prior (messages t (W a) μ) ≤ 2*t*a^2 * av μ D := by
  have h (x : Bool) : Continuous (fun p : Dist Bool => phi (mark a (mag p) x)) :=
    phi_ct.comp ((continuous_apply x).comp ((mark_ct a).comp mag_ct))
  have eq (p : Dist Bool) :
      prior.E (fun x => phi (mark a (mag p) x)) = binary (a*mag p) := by
    norm_num [binary,Dist.E,Fintype.sum_bool,mark,fair]
    ring
  simp only [known,incoming,Dist.left]
  rw [← (av_rules μ).average prior h]
  rw [mul_assoc (2*t)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← av_left μ (a^2) D]
  apply av_mono μ (Dist.continuous_E continuous_const h) (continuous_const.mul D_ct)
  intro p
  rw [eq,Pi.mul_apply,D_formula]
  exact binary_scale ha (mag_mem p)

theorem fixed_bound (ha : |a| ≤ 1) (ht : 0 ≤ t) (hs : 2*t*a^2 ≤ 1)
    {μ : Trial Bool} (hf : Fixed prior (W a) t μ) : bethe prior (W a) t μ ≤ 0 := by
  have he := (fixed_iff (bounded ha) (by norm_num) ht).mp hf
  rw [response,zero_add] at he
  have r := messages_valid (by norm_num) (bounded ha) ht μ
  have hc := r.cloud_entropy prior
  rw [he] at hc
  have hd : av μ D = entropy prior - av μ entropy := by
    unfold D
    rw [av_sub μ continuous_const entropy_ct,av_const]
  have hn : 0 ≤ av μ D :=
    (av_const μ 0).symm.trans_le (av_mono μ continuous_const D_ct D_nn)
  have hz : cost prior (messages t (W a) μ) ≤ 0 := by
    linarith [incoming_bound ha ht μ,mul_le_mul_of_nonneg_right hs hn]
  change cost prior (messages t (W a) μ) - _ ≤ _
  exact sub_nonpos.mpr (hz.trans (mul_nonneg (mul_nonneg (by norm_num) ht)
    (energy_nn (bounded ha) μ)))

/-- The subcritical bound also holds at equality. -/
theorem limit_zero (ha : |a| ≤ 1) (ht : 0 ≤ t) (hs : 2*t*a^2 ≤ 1) :
    Tendsto (Statement.graph prior (W a) t) atTop (𝓝 0) := by
  unfold Statement.graph Statement.poisson
  simp only [Statement.draws_eq]
  change Tendsto (density prior (W a) t) atTop _
  obtain ⟨μ,hf,_,hl⟩ := nonnegative_limit prior (fun z => (bounded ha z).1) ht
  have hn : 0 ≤ bethe prior (W a) t μ := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop 0] with n hn
    let : NeZero n := ⟨hn.ne'⟩
    exact div_nonneg ((graph_valid (V := Fin n) (by norm_num) (bounded ha) ht).cost_nn _)
      (by positivity)
  rwa [le_antisymm (fixed_bound ha ht hs hf) hn] at hl

end
end Selection.Dilute
