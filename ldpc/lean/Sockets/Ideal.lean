module
public import Sockets.SampleMean

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [Fintype Q] {hA : (free A).Nonempty} {R : Rate Q} {f : Dist Q → ℝ}
  {μ ν : Fin k → Trial Q}
variable [Nonempty S] [NeZero n]

variable {P : Fin k → Dist (Option (Fin k))} {U : (Fin k → Trial Q) → Dist S → ℝ}
  {Ψ : Tests Q k} {ρ : Pattern k} {η h : ℝ} {w : Ports k → Wire n k}

theorem benchmark_mean (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty)
    (N : ℕ) : Mean (rowBenchmark M tag hA N) :=
  finite_mean (wireLaw n tag)
    (U := fun e => push (av (netLaw M A e N)) (population M hA e))
    fun _ => (av_mean _).map (population_ct _ _ _)

omit [NeZero n] [Nonempty S] [DecidableEq Y] in
theorem Sound.insertion_ct (l : Sound M b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Continuous (insertion M t) := by
  simp only [show insertion M t = fun μ => J M (stage Q k t) μ + (1-t)*H M.factor μ from
    funext (insertion_eq M t)]
  exact (l.J_ct (stage_allowed Q k l.ge ht)).add
    (continuous_const.mul (H_ct l.fac.toRegular))

omit [NeZero n] [Nonempty S] [DecidableEq Y] in
theorem Sound.inspect_ct (l : Sound M b) (r : Balanced Ψ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (j : Fin k) :
    Continuous fun μ =>
      av (hole M.prior M.localObs (receive M (stage Q k t) μ) j) (inspectAt M Ψ j μ) := by
  have ht' := stage_allowed Q k l.ge ht
  have hv := hole_ct (G := receive M (stage Q k t)) l.loc l.ge M.prior (l.receive_chan ht')
    (deliver_var (G := sent M (stage Q k t)) _ _ (l.vary_sent ht'.const continuous_id)) j
  exact av_vary hv (r.inspect_ct M j)

def idealPay (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty)
    (N : ℕ) (ρ : Pattern k) :=
  sampled M tag hA N Prod.snd (rootPay M.prior (starObs M ρ))

def idealTest (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty)
    (N : ℕ) (Ψ : Tests Q k) (ρ : Pattern k) :=
  ∑ j, idleFee (ρ j) *
    sampled M tag hA N Prod.snd (rootLook M.prior (starObs M ρ) (inspectAt M Ψ j))

theorem Ready.mean_test (l : Ready M tag b) (hA : (free A).Nonempty) (N : ℕ)
    (h : Choice P M.routing t) (ht : t ∈ Set.Icc (0:ℝ) 1) (r : Balanced Ψ) :
    (joint P).E (idealTest M tag hA N Ψ) =
      (1-t) * rowBenchmark M tag hA N
        (fun μ => penaltySum Ψ μ (B M (stage Q k t) μ)) := by
  let V (j : Fin k) (μ : Fin k → Trial Q) :=
    av (hole M.prior M.localObs (receive M (stage Q k t) μ) j) (inspectAt M Ψ j μ)
  have he (μ) : (∑ j, V j μ) = penaltySum Ψ μ (B M (stage Q k t) μ) :=
    inspect_sum l.sound r μ _
  have hd := benchmark_mean M tag hA N
  rw [← funext he,hd.sum univ (f := V) (fun j _ => l.sound.inspect_ct r ht j),mul_sum]
  unfold idealTest
  rw [Dist.sum (joint P) univ (fun ρ j => idleFee (ρ j) *
    sampled M tag hA N Prod.snd (rootLook M.prior (starObs M ρ) (inspectAt M Ψ j)))]
  exact sum_congr rfl fun j _ =>
    (l.mean_look hA N h ht j (r.inspect_ct M j)).trans (hd.left _ (l.sound.inspect_ct r ht j))

theorem Ready.ideal (l : Ready M tag b) (hA : (free A).Nonempty) (N : ℕ)
    (h : Choice P M.routing t) (ht : t ∈ Set.Icc (0:ℝ) 1) (r : Balanced Ψ)
    (hc : ∀ μ, insertion M t μ ≤ c+penaltySum Ψ μ (B M (stage Q k t) μ)) :
    (1-t)*((joint P).E (idealPay M tag hA N) - k*rowBenchmark M tag hA N (H M.factor)) ≤
      (1-t)*c + (joint P).E (idealTest M tag hA N Ψ) := by
  have hd := benchmark_mean M tag hA N
  have hi := l.sound.insertion_ct ht
  have hb : Continuous fun μ => penaltySum Ψ μ (B M (stage Q k t) μ) := r.vary continuous_id (l.sound.B_ct (stage_allowed Q k l.ge ht))
  have hz := hd.mono hi (continuous_const (y := c) |>.add hb) hc
  change rowBenchmark _ _ _ _ _ ≤ rowBenchmark M tag hA N
    (fun μ => c + penaltySum Ψ μ (B M (stage Q k t) μ)) at hz
  rw [hd.add continuous_const hb,hd.const] at hz
  have hH := H_ct l.fac.toRegular
  unfold idealPay
  rw [l.mean_pay hA N h ht,l.mean_test hA N h ht r,
    hd.add hi (g := fun μ => k * H M.factor μ) (continuous_const.mul hH),hd.left _ hH,
    add_sub_cancel_right,← mul_add]
  exact mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht.2)

end
end Sockets

