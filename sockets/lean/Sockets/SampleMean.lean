module
public import Sockets.StarMean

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

omit [NeZero n] [Nonempty S] in
theorem represents_available (M : Model S Q k) (hA : (free A).Nonempty)
    (e : Design n tag) (q : Dist (Config S n)) :
    Represents (population M hA e q) (joint (available hA e)) (fun w => cell M q ∘ w) :=
  ⟨fun _ hf => inputs_population M hA e q hf⟩

omit [NeZero n] [Nonempty S] in
theorem grouped_draws (M : Model S Q k) (hA : (free A).Nonempty)
    (e : Design n tag) (q : Dist (Config S n)) (f : Dist (Ports k → Q) → ℝ) :
    (draws hA e Prod.snd).E (fun w => f (splitLaw M q w)) =
      (iid (joint (available hA e)) (k+1)).E fun w =>
        f (joint (linearize (fun z => cell M q ∘ z) w)) := by
  have he := (draws (I := Ports k) hA e Prod.snd).image_E (fun z i j => z (i,j))
    (fun w => f (joint (linearize (fun z => cell M q ∘ z) w)))
  rw [draws,joint_rows] at he
  exact he.symm

theorem sampled_mean (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty) (N : ℕ)
    (P : Fin k → Dist (Option (Fin k))) (C : Pattern k → ℝ)
    (f : Pattern k → (Fin k → Trial Q) → Dist (Ports k → Q) → ℝ)
    (hf : ∀ ρ, Continuous (Function.uncurry (f ρ)))
    (g : (Fin k → Trial Q) → ℝ)
    (he : ∀ (e : Design n tag) q,
      (joint P).E (fun ρ => (iid (joint (available hA e)) (k+1)).E fun w =>
        C ρ * f ρ (population M hA e q) (joint (linearize (fun z => cell M q ∘ z) w))) =
      g (population M hA e q)) :
    (joint P).E (fun ρ => C ρ * sampled M tag hA N Prod.snd (f ρ)) =
      rowBenchmark M tag hA N g := by
  let G (ρ : Pattern k) (e : Design n tag) (q : Dist (Config S n)) :=
    (draws hA e Prod.snd).E fun w => C ρ * f ρ (population M hA e q) (splitLaw M q w)
  have hc (ρ : Pattern k) (e : Design n tag) (w : Ports k → Wire n k) :
      Continuous fun q => C ρ * f ρ (population M hA e q) (splitLaw M q w) :=
    continuous_const.mul ((hf ρ).comp ((population_ct M hA e).prodMk
      (joint_ct.comp (continuous_pi fun i => cell_ct' M (w i)))))
  have hG (ρ e) : Continuous (G ρ e) := Dist.continuous_E continuous_const (hc ρ e)
  have hv (ρ) : C ρ * sampled M tag hA N Prod.snd (f ρ) =
      (wireLaw n tag).E fun e => av (netLaw M A e N) (G ρ e) := by
    unfold sampled
    rw [← Dist.left]
    refine (wireLaw n tag).eq fun e => ?_
    unfold G
    rw [(av_rules _).average _ (hc ρ e)]
    simp only [av_left,Dist.left]
  simp only [hv]
  rw [Dist.swap]
  refine (wireLaw n tag).eq fun e => ?_
  rw [← (av_rules _).average (joint P) (w := fun ρ => G ρ e) (fun ρ => hG ρ e)]
  refine congrArg (av _) (funext fun q => ?_)
  refine Eq.trans ?_ (he e q)
  exact (joint P).eq fun ρ => grouped_draws M hA e q (fun z => C ρ * f ρ (population M hA e q) z)

theorem Ready.mean_pay (l : Ready M tag b) (hA : (free A).Nonempty) (N : ℕ)
    (h : Choice P M.routing t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (joint P).E (fun ρ => sampled M tag hA N Prod.snd (rootPay M.prior (starObs M ρ))) =
      rowBenchmark M tag hA N (fun μ => insertion M t μ + k * H M.factor μ) := by
  have hx := sampled_mean M tag hA N P (fun _ => 1)
    (fun ρ => rootPay M.prior (starObs M ρ)) (fun ρ => rootPay_ct _ (l.star ρ) _)
    (fun μ => insertion M t μ + k * H M.factor μ)
  simp only [one_mul] at hx
  exact hx fun e q => l.average_pay h ht (represents_available M hA e q)

theorem Ready.mean_look (l : Ready M tag b) (hA : (free A).Nonempty) (N : ℕ)
    (h : Choice P M.routing t) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (j : Fin k) (hu : Continuous (Function.uncurry U)) :
    (joint P).E (fun ρ => idleFee (ρ j) *
      sampled M tag hA N Prod.snd (rootLook M.prior (starObs M ρ) U)) =
      rowBenchmark M tag hA N (fun μ =>
        (1-t) * av (hole M.prior M.localObs (receive M (stage Q k t) μ) j) (U μ)) :=
  sampled_mean M tag hA N P (fun ρ => idleFee (ρ j))
    (fun ρ => rootLook M.prior (starObs M ρ) U) (fun ρ => rootLook_ct _ (l.star ρ) hu)
    _ (fun e q => l.penalty_choice h ht (represents_available M hA e q) j
      (hu.comp (continuous_const.prodMk continuous_id)))

end
end Sockets

