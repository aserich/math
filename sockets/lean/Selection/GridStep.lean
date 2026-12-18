module
public import Selection.MeanStep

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
variable {ε z r d opt : ℝ} {Ψ : Statistic Q} {N : ℕ}

def incrementError (Q : Type) [Fintype Q] (k : ℕ) (T a b h C : ℝ) (n : ℕ) :=
  correction k T n * timeError Q k a b (depError Q h n) +
  C * (1/((n:ℝ)+1) + rootBound Q k b (loadCap Q k T) T h n)

theorem one_over_succ : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

theorem incrementError_small (Q : Type) [Fintype Q] (hk : 1 ≤ k) (T a b h C : ℝ) :
    Tendsto (incrementError Q k T a b h C) atTop (𝓝 0) := by
  have ht := (correction_limit hk T).mul (small_timeError Q k a b h)
  have he := one_over_succ.add (rootBound_small Q hk b (loadCap Q k T) T h)
  simpa only [add_zero,mul_zero] using! ht.add (he.const_mul C)

theorem transfer_bound [NeZero n] (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (hc : 0 ≤ C) (opt : ℝ) (hd : WeakDep ρ (depError Q h n)) :
    transferCost W n T b opt C ρ ≤ opt + incrementError Q k T a b h C n := by
  have hr : 0 ≤ repeats k T n := (H.rest_valid hk ht n).mass_nn.trans_eq (rest_mass n W T)
  have hx := mul_le_mul_of_nonneg_left (hd.time H) (correction_nn k n ht)
  have hy := mul_le_mul_of_nonneg_left (hd.bridgeRoot_le H (loadCap Q k T) ht hr) hc
  unfold transferCost incrementError rootBound
  linarith

theorem grid_increment [NeZero n] [NeZero N] (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (hh : 0 < h) (hc : 0 ≤ C) (hn : n ≤ N)
    (hΨ : Centered Ψ) (hl : ∀ z ∈ Set.Icc (0:ℝ) h, localBound (n := n) p W T z b opt C Ψ) :
    gridTotal p W T h N (n+1) - gridTotal p W T h N n ≤
      opt + incrementError Q k T a b h C n := by
  have h1 (i) (hi : i < N) := mean_cost H hk ht (dose_nn N hh.le i) hΨ
    (hl _ ⟨dose_nn N hh.le i,dose_le hh.le hi.le⟩)
  have ha := grid_le h1
  rw [grid_sub,mean_transfer H] at ha
  have hd : WeakDep (smoothed p n W (earlier k T n) 0 0 N h) (depError Q h n) :=
    smooth_dep (full_valid (Valid.zero H.one) H.bound (earlier_mem _ _ ht).1)
      (Valid.zero H.one) H.high hh hn _
  exact ha.trans (transfer_bound H hk ht hc opt hd)

theorem Optimum.increments (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (ho : Optimum p W T 0 opt) (he : 0 < ε) :
    ∃ h ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ n in atTop, ∀ N ≥ n,
      gridTotal p W T h N (n+1) - gridTotal p W T h N n ≤ opt + ε := by
  have h4 : 0 < ε/4 := by positivity
  obtain ⟨Ψ,hΨ,h,hh,C,hC,hg⟩ := ho.local_estimate H hk ht h4
  have hd := (incrementError_small Q hk T a b h C).eventually (ge_mem_nhds h4)
  refine ⟨h,hh,?_⟩
  filter_upwards [hg,hd,eventually_gt_atTop 0] with n hn hδ hn' N hN
  let : NeZero n := ⟨hn'.ne'⟩
  let : NeZero N := ⟨(hn'.trans_le hN).ne'⟩
  exact (grid_increment H hk ht hh.1 hC hN hΨ hn).trans (by linarith)

end
end Selection

