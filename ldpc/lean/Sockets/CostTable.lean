module
public import Sockets.TensorLaw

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
variable {W : Rate (Config Q k)} {V : Fin d → Rate (Config Q k)} {h : ℝ}

theorem population_E (M : Model S Q k) (hA : (free A).Nonempty) (e : Design n tag)
    (q : Dist (Config S n)) (i : Fin k) :
    Same (av (population M hA e q i)) (push (available hA e i).E (cell M q)) := by
  constructor
  intro f hf
  rw [population_av M hA e q i hf,push,available_E]

theorem inputs_population (M : Model S Q k) (hA : (free A).Nonempty) (e : Design n tag)
    (q : Dist (Config S n)) {g : (Fin k → Dist Q) → ℝ} (hg : Continuous g) :
    inputs (population M hA e q) g =
      (joint (available hA e)).E fun w => g (cell M q ∘ w) :=
  tensor_discrete (E := fun i => av (population M hA e q i)) (fun _ => av_mean _)
    (available hA e) (fun _ => cell M q) (population_E M hA e q) hg

theorem row_fees (M : Model S Q k) (hA : (free A).Nonempty) (e : Design n tag)
    (q : Dist (Config S n)) (hb : 1 ≤ b) (h : ∀ i, Chan (V i) b) :
    (draws hA e Prod.snd).E (fun w => gain (coupledRows V) (splitLaw M q w)) =
      ∑ i, H (V i) (population M hA e q) := by
  simp only [splitLaw,coupled_gain hb h,Function.comp_apply]
  rw [Dist.sum (draws hA e (I := Wire d k) Prod.snd) univ (fun w i => edge (V i) fun j => cell M q (w (i,j)))]
  refine sum_congr rfl fun i _ => ?_
  rw [H,inputs_population _ _ _ _ (edge_ct (h i).toRegular)]
  exact joint_row (fun x : Wire d k => available hA e x.2) i
    (fun z => edge (V i) (cell M q ∘ z))

omit [DecidableEq Y] in
theorem test_fee (hb : 1 ≤ b) (l : ∀ i, Chan (D i) b) (μ : Fin k → Trial Q) :
    H (testRow D) μ = price μ D := by
  have he (u : Fin k → Dist Q) : edge (testRow D) u = ∑ i, gain (D i) (u i) :=
    gain_testRow hb l u
  rw [H,funext he,(inputs_mean μ).sum univ (f := fun i u => gain (D i) (u i))
    (fun i _ => (l i).gain_ct.comp (continuous_apply i))]
  refine sum_congr rfl fun i _ => ?_
  have h := tensor_resample (D := fun i => av (μ i)) (fun i => av_mean (μ i))
    (g := fun u => gain (D i) (u i)) ((l i).gain_ct.comp (continuous_apply i)) i
  simp only [Function.update_self] at h
  exact h.symm.trans ((inputs_mean μ).const _)

variable [Nonempty S] [NeZero n]

theorem sampled_as {I : Type} [Fintype I] [DecidableEq I] (M : Model S Q k)
    (tag : Fin k → Y) (hA : (free A).Nonempty) (N : ℕ) (u : I → Fin k)
    {G : (Fin k → Trial Q) → Dist (I → Q) → ℝ} (hg : Continuous (Function.uncurry G))
    {g : (Fin k → Trial Q) → ℝ}
    (h : ∀ (e : Design n tag) q, (draws hA e u).E (fun w =>
      G (population M hA e q) (splitLaw M q w)) = g (population M hA e q)) :
    sampled M tag hA N u G = rowBenchmark M tag hA N g := by
  refine (wireLaw n tag).eq fun e => ?_
  refine ((av_rules _).average (draws hA e u) (w := fun w q =>
    G (population M hA e q) (splitLaw M q w)) ?_).symm.trans ?_
  · exact fun _ => hg.comp ((population_ct _ _ _).prodMk
      (joint_ct.comp (continuous_pi fun _ => cell_ct' _ _)))
  exact congrArg (av _) (funext fun q => h e q)

theorem sampled_rows (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty)
    (N : ℕ) (hb : 1 ≤ b) (hv : ∀ i, Block (V i) b) :
    sampled M tag hA N Prod.snd (fun _ => gain (coupledRows V)) =
      ∑ i, rowBenchmark M tag hA N (H (V i)) := by
  rw [sampled_as M tag hA N Prod.snd (G := fun _ => gain (coupledRows V)) ((coupled_block hb hv).gain_ct.comp continuous_snd)
    (g := fun μ => ∑ i, H (V i) μ)
    (fun e q => row_fees M hA e q hb (fun i => (hv i).toChan))]
  unfold rowBenchmark
  rw [← Dist.sum (wireLaw n tag) univ (fun e i => av (netLaw M A e N) fun q => H (V i) (population M hA e q))]
  exact (wireLaw n tag).eq fun e => av_sum univ (f := fun q i => H (V i) (population M hA e q))
    fun i _ => (H_ct (hv i).toRegular).comp (population_ct M hA e)

end
end Sockets

