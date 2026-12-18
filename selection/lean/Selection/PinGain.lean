module
public import Selection.PinRate

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {s : ℝ} {K : Rate Q}

def varList (f : Config Q n → ℝ) (c : Q) (q : Dist (Config Q n)) :=
  ∑ i, (covariance q f (indicator i c))^2

theorem cov_ct {S : Type} [Fintype S] (f g : S → ℝ) :
    Continuous (fun q => covariance q f g) :=
  (E_p_ct _).sub ((E_p_ct f).mul (E_p_ct g))

theorem varList_ct (f : Config Q n → ℝ) (c : Q) : Continuous (varList f c) :=
  continuous_finsetSum _ fun i _ => (cov_ct f (indicator i c)).pow _

theorem varList_nn (f : Config Q n → ℝ) (c : Q) (q : Dist (Config Q n)) :
    0 ≤ varList f c q := sum_nonneg fun _ _ => sq_nonneg _

def pinFactor (Q : Type) [Fintype Q] (h : ℝ) :=
  exp (-h * (Fintype.card Q + (1:ℝ))) / 2

theorem pinFactor_pos (Q : Type) [Fintype Q] (h : ℝ) : 0 < pinFactor Q h := by
  unfold pinFactor
  positivity

theorem pin_gain (hs : 0 ≤ s) (f : Config Q n → ℝ) (c : Q) (q : Dist (Config Q n)) :
    s * pinFactor Q (s*n) * varList f c q ≤
    av (update q (pinRate Q n s)) (moment f) - moment f q := by
  have r := pin_valid Q n hs
  rw [moment_decomp (r.update_bary q)]
  refine le_trans ?_ (r.single_event q (surprise_ct q f) (fun _ => sq_nonneg _))
  rw [pin_mass,pin_apply]
  have hw (i : Fin n) : exp (-s*n) * ((covariance q f (indicator i c))^2 / 2) ≤
      ∑ y, weighted q (surprise q f) ((q : Config Q n → ℝ) * drift (pinRate Q n s) *
        liftSite i (coordinate y)) :=
    (pin_pay s q f i c).trans (single_le_sum (f := fun y => weighted q (surprise q f)
      ((q : Config Q n → ℝ) * drift (pinRate Q n s) * liftSite i (coordinate y)))
      (fun _ _ => weighted_nonneg q (fun _ => sq_nonneg _) _) (mem_univ c))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hw i)) hs) (exp_pos _).le)
  rw [← mul_sum,← Finset.sum_div,pinFactor,varList]
  rw [show -(s * n) * (Fintype.card Q + (1:ℝ)) =
    -(s * (n * (Fintype.card Q:ℝ))) + -s * n by ring,exp_add]
  exact le_of_eq (by ring)

theorem pin_gain_lower {h : ℝ} (hs : 0 ≤ s) (hh : s*n ≤ h)
    (f : Config Q n → ℝ) (c : Q) (q : Dist (Config Q n)) :
    s * pinFactor Q h * varList f c q ≤
    av (update q (pinRate Q n s)) (moment f) - moment f q := by
  have hl : pinFactor Q h ≤ pinFactor Q (s*n) := by
    unfold pinFactor
    gcongr
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hs)
    (varList_nn _ _ _)).trans (pin_gain hs _ _ _)

theorem pin_gain_tower (r : Valid R b) (p : Dist (Config Q n)) {h : ℝ}
    (hs : 0 ≤ s) (hh : s*n ≤ h) (f : Config Q n → ℝ) (c : Q) :
    s * pinFactor Q h * av (update p R) (varList f c) ≤
    av (update p (R + pinRate Q n s)) (moment f) - av (update p R) (moment f) := by
  have k := pin_valid Q n hs
  have hc : Continuous fun q => av (update q (pinRate Q n s)) (moment f) :=
    (av_ct (moment_ct f)).comp k.update_ct
  rw [r.tower k p (moment_ct f),← av_sub _ hc (moment_ct f),← av_left]
  exact av_mono _ (continuous_const.mul (varList_ct f c)) (hc.sub (moment_ct f))
    (pin_gain_lower hs hh f c)

theorem clock_gain (r : Valid R b) (l : Valid K b) (p : Dist (Config Q n))
    {h : ℝ} (hs : 0 ≤ s) (hh : s*n ≤ h) (f : Config Q n → ℝ) (c : Q) :
    s * pinFactor Q h * av (update p R) (varList f c) ≤
    av (update p (R + sites n (s • (pins Q + K)))) (moment f) -
      av (update p R) (moment f) := by
  have k := pin_valid Q n hs
  have w := (r.widen (le_max_left b 2)).plus (k.widen (le_max_right b 2))
  have ho := w.below_add ((l.scale hs).sites_valid n) p _ (moment_c f)
  rw [smul_add,sites_add,sites_scale n s (pins Q),← add_assoc]
  exact (pin_gain_tower r p hs hh f c).trans (sub_le_sub ho le_rfl)

end
end Selection

