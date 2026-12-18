module
public import Sockets.Repeated

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {n k m j l : ℕ} {a b d t c C : ℝ} {p : Dist S}
  {L K M : Rate (Config S n)} {R : Rate S}
variable [Nonempty S] [NeZero n] {q : Dist (Config S n)} {ρ : Trial (Config S n)}
  {f : Config S n → ℝ} {w : Fin n} {u : S}

def disclosure (S : Type) [Fintype S] [Nonempty S] (n : ℕ) [NeZero n] :=
  pick (uni n) fun i => revealAt (fun z : Config S n => z i)

def pinsAt (L : Rate (Config S n)) (j : ℕ) := L ⋆ₛ copies (disclosure S n) j

def scattered (q : Dist (Config S n)) (L : Rate (Config S n)) (m : ℕ) :=
  gridLaw q m fun j => out q (pinsAt L j)

theorem disclosure_block (S : Type) [Fintype S] [Nonempty S] (n : ℕ) [NeZero n] :
    Block (disclosure S n) (Fintype.card S) :=
  pick_block _ (expose_block S).ge fun _ => reveal_block _

theorem Block.pin (r : Block L a) (j : ℕ) :
    Block (pinsAt L j) (a * (Fintype.card S:ℝ)^j) :=
  r.times ((disclosure_block S n).repeatN j)

@[simp] theorem pinsAt_zero (L : Rate (Config S n)) : pinsAt L 0 = L := by simp [pinsAt]

theorem pinsAt_add (L : Rate (Config S n)) (j l : ℕ) :
    pinsAt L (j+l) = pinsAt L j ⋆ₛ copies (disclosure S n) l := by
  rw [pinsAt,pinsAt,copies_add,together_assoc]

theorem pinsAt_next (L : Rate (Config S n)) (j : ℕ) :
    pinsAt L (j+1) = pinsAt L j ⋆ₛ disclosure S n := by
  rw [pinsAt_add,copies_next,copies_zero,together_skip]

theorem disclosure_pay (q : Dist (Config S n)) (f : Config S n → ℝ) (u : S) :
    (uni n).E (fun i => (covariance q f (indicator i u))^2) ≤
      av (out q (disclosure S n)) (moment f) - moment f q := by
  rw [disclosure,out_pick _ (expose_block S).ge (fun i => reveal_block _) _ (moment_ct f)]
  have he := (uni n).mono fun i => reveal_pay q (fun z => z i) f u
  rw [Dist.sub,Dist.const] at he
  exact he

theorem Block.pin_increment (r : Block L a) (q : Dist (Config S n))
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

theorem uni_grid {I : Type} [Fintype I] (p : Dist I) (m : ℕ) [NeZero m] (f : I → ℕ → ℝ) :
    p.E (fun i => grid m (f i)) = grid m (fun j => p.E fun i => f i j) := by
  simp only [grid_fin]
  exact p.swap (uni m) (fun i j => f i j)

theorem Block.pin_budget (r : Block L a) (q : Dist (Config S n)) (hf : ∀ i, |f i| ≤ 1)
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
    exact (r.pin j).pin_increment q f u
  refine (grid_le he).trans ?_
  rw [grid_tel]
  refine div_le_div_of_nonneg_right ((sub_le_self _ ?_).trans ?_) (by positivity)
  · exact (av_mean _).pos (moment_ct f) fun _ _ => sq_nonneg _
  exact (av_mono _ (moment_ct f) continuous_const fun x => by
    unfold moment
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (x.abs_bound hf)).trans_eq (av_const _ _)

def pinError (m : ℕ) := √(1/(m:ℝ))

theorem pinError_small : Tendsto pinError atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using!
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt

theorem Block.independent_grid (r : Block L a) (q : Dist (Config S n)) (m : ℕ) [NeZero m] :
    WeakDep (scattered q L m) (pinError m) := by
  intro f hf u
  refine Real.le_sqrt_of_sq_le (((uni n).jensen_sq _).trans
    (le_trans ?_ (r.pin_budget q hf u m)))
  refine (uni n).mono fun i => ?_
  simpa only [sq_abs] using av_jensen_sq (scattered q L m) (cov_ct f (indicator i u)).abs
end
end Sockets

