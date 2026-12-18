module
public import Sockets.Panel

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {n k m j l : ℕ} {a b d t c C : ℝ} {p : Dist S}
  {L K M : Rate (Config S n)} {R : Rate S}
variable [Nonempty S] [NeZero n] {q : Dist (Config S n)} {ρ : Trial (Config S n)}
  {f : Config S n → ℝ} {w : Fin n} {u : S}

theorem Chan.pins (r : Chan L a) (j : ℕ) :
    Chan (pinsAt L j) (a * (Fintype.card S:ℝ)^j) :=
  r.both ((disclosure_block S n).repeatN j).toChan

theorem Chan.pin_increment (r : Chan L a) (q : Dist (Config S n))
    (f : Config S n → ℝ) (u : S) :
    (uni n).E (fun i => av (out q L) (fun x => (covariance x f (indicator i u))^2)) ≤
      av (out q (L ⋆ₛ disclosure S n)) (moment f) - av (out q L) (moment f) := by
  have hc : Continuous (fun x : Dist (Config S n) => av (out x (disclosure S n)) (moment f)) :=
    (av_ct (moment_ct f)).comp (disclosure_block S n).out_ct
  have hv (i : Fin n) : Continuous fun x => (covariance x f (indicator i u))^2 :=
    (cov_ct _ _).pow _
  rw [r.tower (disclosure_block S n).toChan _ (moment_ct f),← av_sub _ hc (moment_ct f),
    ← (av_reg _).average (uni n) (w := fun i x => (covariance x f (indicator i u))^2) hv]
  exact av_mono _ (Dist.continuous_E continuous_const hv) (hc.sub (moment_ct f))
    fun _ => disclosure_pay _ f u

theorem Chan.pin_budget (r : Chan L a) (q : Dist (Config S n)) (hf : ∀ i, |f i| ≤ 1)
    (u : S) (m : ℕ) [NeZero m] :
    (uni n).E (fun i => av (scattered q L m) (fun x =>
      (covariance x f (indicator i u))^2)) ≤ 1/(m:ℝ) := by
  have hv (i : Fin n) : Continuous fun x => (covariance x f (indicator i u))^2 :=
    (cov_ct _ _).pow _
  simp only [scattered,fun i => av_gridLaw q m (fun j => out q (pinsAt L j)) (hv i)]
  rw [uni_grid (uni n) m (fun i j => av (out q (pinsAt L j)) (fun x =>
    (covariance x f (indicator i u))^2))]
  let F (i) := av (out q (pinsAt L i)) (moment f)
  have he (j) (_ : j < m) : (uni n).E (fun i => av (out q (pinsAt L j)) (fun x =>
      (covariance x f (indicator i u))^2)) ≤ F (j+1) - F j := by
    unfold F
    rw [pinsAt_next]
    exact (r.pins j).pin_increment q f u
  refine (grid_le he).trans ?_
  rw [grid_tel]
  refine div_le_div_of_nonneg_right ((sub_le_self _ ?_).trans ?_) (by positivity)
  · exact (av_mean _).pos (moment_ct f) fun _ _ => sq_nonneg _
  exact (av_mono _ (moment_ct f) continuous_const fun x => by
    unfold moment
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (x.abs_bound hf)).trans_eq (av_const _ _)

theorem Chan.independent_grid (r : Chan L a) (q : Dist (Config S n)) (m : ℕ) [NeZero m] :
    WeakDep (scattered q L m) (pinError m) := by
  intro f hf u
  refine Real.le_sqrt_of_sq_le (((uni n).jensen_sq _).trans
    (le_trans ?_ (r.pin_budget q hf u m)))
  refine (uni n).mono fun i => ?_
  simpa only [sq_abs] using av_jensen_sq (scattered q L m) (cov_ct f (indicator i u)).abs
end
end Sockets

