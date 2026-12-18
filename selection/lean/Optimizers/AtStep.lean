module
public import Optimizers.AtMean

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable {ρ : Trial (Config Q n)}

def errorAt (L : Rate Q) (k : ℕ) (T a b h C : ℝ) (n : ℕ) :=
  correction k T n * timeError Q k a b (depError Q h n) +
  C * (1/((n:ℝ)+1) + rootBound Q k b (cap L k T) T h n)

theorem errorAt_small (L : Rate Q) (hk : 1 ≤ k) (T a b h C : ℝ) :
    Tendsto (errorAt L k T a b h C) atTop (𝓝 0) := by
  have ht := (correction_limit hk T).mul (small_timeError Q k a b h)
  have he := one_over_succ.add (rootBound_small Q hk b (cap L k T) T h)
  simpa only [add_zero,mul_zero] using! ht.add (he.const_mul C)

theorem bound_average [NeZero n] (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (hc : 0 ≤ C) (opt : ℝ) (hd : WeakDep ρ (depError Q h n)) :
    incrementAt L W n T b opt C ρ ≤ opt + errorAt L k T a b h C n := by
  have hr : 0 ≤ repeats k T n := (H.rest_valid hk ht n).mass_nn.trans_eq (rest_mass n W T)
  have hx := mul_le_mul_of_nonneg_left (hd.time H) (correction_nn k n ht)
  have hy := mul_le_mul_of_nonneg_left (hd.bridgeRoot_le H (cap L k T) ht hr) hc
  unfold incrementAt errorAt rootBound
  linarith

theorem grid_increase (l : Valid L b) [NeZero n] [NeZero N] (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (hh : 0 < h) (hc : 0 ≤ C) (hn : n ≤ N)
    (hΨ : Centered Ψ) (hl : ∀ z ∈ Set.Icc (0:ℝ) h, localAt L (n := n) p W T z b opt C Ψ) :
    gridAt L p W T h N (n+1) - gridAt L p W T h N n ≤
      opt + errorAt L k T a b h C n := by
  have h1 (i) (hi : i < N) := average_cost l H hk ht (dose_nn N hh.le i) hΨ
    (hl _ ⟨dose_nn N hh.le i,dose_le hh.le hi.le⟩)
  have ha := grid_le h1
  rw [grid_sub,average_transfer L H] at ha
  have hd : WeakDep (smoothed p n W (earlier k T n) L 0 N h) (depError Q h n) :=
    smooth_dep (full_valid l H.bound (earlier_mem _ _ ht).1)
      (Valid.zero H.one) H.high hh hn _
  exact ha.trans (bound_average H hk ht hc opt hd)

theorem increases (l : Valid L b) (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (ho : Optimum p W T L opt) (he : 0 < ε) :
    ∃ h ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ n in atTop, ∀ N ≥ n,
      gridAt L p W T h N (n+1) - gridAt L p W T h N n ≤ opt + ε := by
  have h4 : 0 < ε/4 := by positivity
  obtain ⟨Ψ,hΨ,h,hh,C,hC,hg⟩ := local_L l H hk ht ho h4
  have hd := (errorAt_small L hk T a b h C).eventually (ge_mem_nhds h4)
  refine ⟨h,hh,?_⟩
  filter_upwards [hg,hd,eventually_gt_atTop 0] with n hn hδ hn' N hN
  let : NeZero n := ⟨hn'.ne'⟩
  let : NeZero N := ⟨(hn'.trans_le hN).ne'⟩
  exact (grid_increase l H hk ht hh.1 hC hN hΨ hn).trans (by linarith)

end
end Selection.Optimizers
