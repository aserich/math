module
public import Selection.XorModel

@[expose] public section
namespace Selection.Xor
open Real Finset MeasureTheory Filter Topology
noncomputable section

/-- Relative entropy from the uniform input. -/
def D (p : Dist Bits) := entropy prior - entropy p

theorem D_ct : Continuous D := continuous_const.sub entropy_ct

theorem D_formula (p : Dist Bits) :
    D p = prior.E (fun y => phi (4*p y)) := by
  have he (y : Bits) : 1/4 * phi (4*p y) =
      p y * log (p y) - p y * log (1/4) - p y + 1/4 := by
    by_cases h : p y = 0
    · simp [phi,h]
    rw [phi,log_mul (by norm_num) h,one_div,log_inv]
    ring
  have hp : prior.E (fun y => log (prior y)) = log (1/4) := by
    simp only [fair,Dist.const]
  rw [D,entropy,hp,entropy]
  simp only [Dist.E,fair,he,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,p.one,sum_const,card_univ,Bits,Fintype.card_prod,Fintype.card_bool]
  norm_num
  ring

/-- Data processing for any balanced two-slot channel in this example. -/
theorem contraction (K : Bits → Bits → ℝ)
    (h : ∀ x y, 0 ≤ K x y) (hr : ∀ x, prior.E (K x) = 1)
    (hc : ∀ y, prior.E (fun x => K x y) = 1) (p : Dist Bits) :
    prior.E (fun x => phi (p.E (K x))) ≤ D p := by
  have h1 (x) : phi (p.E (K x)) ≤ prior.E (fun y => K x y * phi (4*p y)) := by
    let r : Dist Bits := ⟨fun y => prior y * K x y,
      fun y => mul_nonneg (prior.nn _) (h x y),hr x⟩
    have j := strictConvexOn_mul_log.convexOn.map_sum_le
      (p := fun y => 4*p y) (fun y _ => r.nn y) r.one
      (fun y _ => show 0 ≤ 4*p y by exact mul_nonneg (by norm_num) (p.nn _))
    simp only [smul_eq_mul] at j
    have e : r.E (fun y => 4*p y) = p.E (K x) := by
      refine sum_congr rfl fun y _ => ?_
      change prior y * K x y * (4*p y) = _
      rw [fair]
      ring
    have h2 : r.E (fun y => phi (4*p y)) =
        prior.E (fun y => K x y * phi (4*p y)) :=
      sum_congr rfl fun y _ => mul_assoc _ _ _
    rw [← h2,← e,phi]
    simp only [phi,Dist.add,Dist.sub,Dist.const]
    gcongr
    exact j
  refine (prior.mono h1).trans_eq ?_
  rw [prior.swap prior (fun x y => K x y * phi (4*p y)),D_formula]
  simp only [Dist.right,hc,one_mul]

variable {a t : ℝ}

theorem averaged_contraction (K : Bits → Bits → ℝ)
    (h : ∀ x y, 0 ≤ K x y) (hr : ∀ x, prior.E (K x) = 1)
    (hc : ∀ y, prior.E (fun x => K x y) = 1) (μ : Trial Bits) :
    prior.E (fun x => av μ (fun p => phi (p.E (K x)))) ≤ av μ D := by
  have he (x : Bits) : Continuous (fun p : Dist Bits => phi (p.E (K x))) :=
    phi_ct.comp (Dist.continuous_E continuous_id fun _ => continuous_const)
  rw [← (av_rules μ).average prior he]
  exact av_mono μ (Dist.continuous_E continuous_const he) D_ct (contraction K h hr hc)

theorem incoming_bound (ha : a ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (μ : Trial Bits) :
    known prior (messages t (W a) μ) ≤ 2*t * av μ D := by
  let K := fun (x y : Bits) => if x.1 = y.2 then 1+a else 1-a
  have h (x y : Bits) : 0 ≤ K x y := (bounded ha ![x,y]).1
  have hr (x : Bits) : prior.E (K x) = 1 := by
    rw [uniform_E]; unfold K; cases x.1 <;> norm_num
  have hc (y : Bits) : prior.E (fun x => K x y) = 1 := by
    rw [uniform_E]; unfold K; cases y.2 <;> norm_num <;> ring
  simp only [known,incoming,source,target,Dist.left,Dist.add]
  rw [mul_comm 2, mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (averaged_contraction K h hr hc μ)
    (averaged_contraction (fun y x => K x y) (fun y x => h x y) hc hr μ)) ht


theorem fixed_bound (ha : a ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (hsmall : 2*t < 1)
    {μ : Trial Bits} (hf : Fixed prior (W a) t μ) : bethe prior (W a) t μ ≤ 0 := by
  have he := (fixed_iff (bounded ha) (by norm_num) ht).mp hf
  rw [response,zero_add] at he
  have r := messages_valid (by norm_num) (bounded ha) ht μ
  have hc := r.cloud_entropy prior
  rw [he] at hc
  have hd : av μ D = entropy prior - av μ entropy := by
    unfold D
    rw [av_sub μ continuous_const entropy_ct,av_const]
  have hn : 0 ≤ av μ D := by
    refine (av_const μ 0).symm.trans_le (av_mono μ continuous_const D_ct ?_)
    intro p
    rw [D_formula]
    exact prior.nonneg fun x => phi_nn (mul_nonneg (by norm_num) (p.nn x))
  have hz : cost prior (messages t (W a) μ) ≤ 0 := by
    linarith [incoming_bound ha ht μ,mul_le_mul_of_nonneg_right hsmall.le hn]
  change cost prior (messages t (W a) μ) - _ ≤ _
  exact sub_nonpos.mpr (hz.trans (mul_nonneg (mul_nonneg (by norm_num) ht)
    (energy_nn (bounded ha) μ)))

theorem limit_zero (ha : a ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (hsmall : 2*t < 1) :
    Tendsto (density prior (W a) t) atTop (𝓝 0) := by
  obtain ⟨μ,hf,_,hl⟩ := nonnegative_limit prior (fun z => (bounded ha z).1) ht
  have hn : 0 ≤ bethe prior (W a) t μ := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop 0] with n hn
    let : NeZero n := ⟨hn.ne'⟩
    exact div_nonneg ((graph_valid (V := Fin n) (by norm_num) (bounded ha) ht).cost_nn _)
      (by positivity)
  rwa [le_antisymm (fixed_bound ha ht hsmall hf) hn] at hl

end
end Selection.Xor

