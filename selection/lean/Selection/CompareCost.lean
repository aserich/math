module
public import Selection.ReadPair

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {U : Rate (Config Q (n+1))} {T B : ℝ}
variable {P : Rate (Copies Q n)} {F : Config Q n → ℝ} {c : Q}
variable {w : Copies Q n → ℝ}

variable {ε x y : ℝ}

def logConst (ε : ℝ) := 1 + |log ε| + ε

theorem logConst_nn (he : 0 ≤ ε) : 0 ≤ logConst ε := by unfold logConst; positivity

theorem xlog_tangent (hy : 0 ≤ y) (hx : 0 < x) :
    (1+log x)*y - x ≤ y * log y := by
  rcases hy.eq_or_lt with he|h
  · rw [← he]
    linarith
  have hh := phi_support hx h
  unfold phi at hh
  linarith

theorem xlog_upper (he : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*log x - y*log y ≤ ε + logConst ε * |x-y| + x * |x-y| := by
  have hp := add_pos_of_nonneg_of_pos hx he
  have hu : x * log x ≤ x * log (x+ε) := by
    rcases hx.eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (log_le_log h (le_add_of_nonneg_right he.le)) hx
  have hl : |1 + log (x+ε)| ≤ logConst ε + x := by
    rw [abs_le,logConst]
    constructor <;> linarith [log_le_log he (le_add_of_nonneg_left hx),log_le_self hp.le,
      neg_le_abs (log ε),abs_nonneg (log ε)]
  have he' : (1 + log (x+ε))*(x-y) ≤ (logConst ε + x) * |x-y| :=
    (le_abs_self _).trans (by rw [abs_mul]
                              exact mul_le_mul_of_nonneg_right hl (abs_nonneg _))
  linarith [xlog_tangent hy hp]

def costCoeff (b B ε : ℝ) := logConst ε + √(replicaCap b B)

theorem costCoeff_nn (b B : ℝ) (he : 0 ≤ ε) : 0 ≤ costCoeff b B ε :=
  add_nonneg (logConst_nn he) (sqrt_nonneg _)

theorem Bridge.cost_le (h : Bridge P q b B D) (p : Dist Q) (he : 0 < ε) :
    cost (adjoin p q) (pull P Sum.inl) ≤
      cost p (pull P Sum.inr) + ε + costCoeff b B ε * √D := by
  have r := h.valid
  have hp := new_mod p q
  have hd := likError_mod p q
  have hc : Growth (fun w => newLik p q w * log (newLik p q w)) :=
    lik_growth (adjoin p q) Sum.inl
  have hm : Growth (fun w : Copies Q n → ℝ => msgLik p w * log (msgLik p w)) :=
    lik_growth p ideal
  have hu := r.ref_le (hc.sub hm)
    (((growth_const ε).add (hd.growth.left (logConst ε))).add (hp.mul hd))
    (fun _ hw => xlog_upper he (new_nn p q hw) (msg_nn p hw))
  rw [r.ref_sub hc hm,r.ref_add ((growth_const ε).add (hd.growth.left _)) (hp.mul hd),
    r.ref_add (growth_const _) (hd.growth.left _),r.ref_const,r.ref_left hd.ct] at hu
  have h2 : refMean P (fun w => likError p q w ^ 2) ≤ D := by
    simpa only [likError,sq_abs] using h.lik_sq p
  have hh := r.ref_cauchy hp hd (replicaCap_pos b B) (h.new_sq p) h2
  rw [sqrt_mul (replicaCap_pos b B).le] at hh
  rw [ref_cost,ref_cost]
  change refMean P (fun w => newLik p q w * log (newLik p q w)) ≤
    refMean P (fun w => msgLik p w * log (msgLik p w)) + _
      + costCoeff b B ε * √D
  rw [costCoeff]
  linarith [mul_le_mul_of_nonneg_left (h.likError_le p) (logConst_nn he.le)]

theorem paired_predicted_cost [NeZero n] (H : Window W a b) (hs : 0 ≤ s)
    (l : Valid L b) (u : Valid U b) (q : Dist (Config Q n)) (p : Dist Q) :
    cost p (pull (paired W s L U q) Sum.inr) = cost p (predicted W s L q) := by
  have he := (paired_ideal W s L u q).cost_eq ((H.pair_valid hs l u q).pull _) p
  rw [he,cost,cost,cloud_eq,cloud_eq,(H.predict_valid hs l q).observe_dummy u.mass_nn growth_score]

theorem paired_predicted_test [NeZero n] (H : Window W a b) (hs : 0 ≤ s)
    (l : Valid L b) (u : Valid U b) (q : Dist (Config Q n)) (p : Dist Q)
    {g : Dist Q → ℝ} (hg : Continuous g) :
    av (update p (pull (paired W s L U q) Sum.inr)) g =
      av (response p W s L (empirical q)) g := by
  have r := H.pair_valid hs l u q
  have v := H.predict_valid hs l q
  rw [(r.pull Sum.inr).update_test p hg, (paired_ideal W s L u q).observe_eq
    (r.pull Sum.inr).toRegular (weighted_ct p hg),
    v.observe_dummy u.mass_nn (growth_weighted p hg)]
  exact (v.update_test p hg).symm

end
end Selection

