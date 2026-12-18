module
public import Selection.Insertion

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

def loadCap (Q : Type) [Fintype Q] (k : ℕ) (T : ℝ) :=
  Fintype.card Q + T * k + 1

theorem load_bound [NeZero n] (W : Config Q k → ℝ) (ht : 0 ≤ T)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hr : repeats k T n ≤ 1) :
    mass (side Q z) + earlier k T n * k + mass (restRate n W T) ≤ loadCap Q k T := by
  rw [loadCap,side_mass,rest_mass]
  exact add_le_add (add_le_add (mul_le_of_le_one_left (by positivity) hz.2)
    (mul_le_mul_of_nonneg_right (earlier_mem _ _ ht).2 (by positivity))) hr

def localBound [NeZero n] (p : Dist Q) (W : Config Q k → ℝ)
    (T z b opt C : ℝ) (Ψ : Statistic Q) :=
  ∀ q : Dist (Config Q n),
    addCost p (addition n W T (side Q z)) q ≤
      opt + addTest p (addition n W T (side Q z)) Ψ q +
      correction k T n * energy W (empirical q) +
      C * (1/((n:ℝ)+1) + bridgeRoot W b (loadCap Q k T) T (repeats k T n) q)

theorem local_estimate [NeZero n] (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (hz : z ∈ Set.Icc (0:ℝ) 1) (hr : repeats k T n ≤ 1)
    (he : 0 < ε) (hΨ : Continuous Ψ) (hu : SupportsUpper p W (earlier k T n) z Ψ (opt + ε))
    (hf : ∀ {q : Dist (Config Q n)} {P : Rate (Copies Q n)} {b B D : ℝ},
      Bridge P q b B D → ∀ p : Dist Q,
      av (update p (pull P Sum.inr)) (atLaw Ψ (empirical q)) ≤
      av (update (adjoin p q) (pull P Sum.inl)) (inspect Ψ 0) +
      ε + C * (1/((n:ℝ)+1) + √D)) :
    localBound (n := n) p W T z b (opt+3*ε) (C + costCoeff b (loadCap Q k T) ε) Ψ := by
  intro q
  have hs := earlier_mem k n ht
  have l := side_valid Q H.high hz.1
  have u := H.rest_valid hk ht n
  have h := H.bridge hs l u q (load_bound W ht hz hr)
  have hc := h.cost_le p he
  have htest := hf h p
  rw [paired_actual,paired_predicted_cost H hs.1 l u,rest_mass] at hc
  rw [paired_actual,paired_predicted_test H hs.1 l u _ _ (atLaw_ct hΨ _),rest_mass] at htest
  have hx := hu (empirical q)
  have hh := H.energy_correction hk ht q
  have hnn := mul_nonneg (costCoeff_nn b (loadCap Q k T) he.le)
    (show (0:ℝ) ≤ 1/((n:ℝ)+1) by positivity)
  unfold value evalStat at hx
  unfold predicted at hc
  unfold addCost addTest addition bridgeRoot
  linarith

theorem Optimum.local_estimate (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (ho : Optimum p W T 0 opt) (he : 0 < ε) :
    ∃ Ψ : Statistic Q, Centered Ψ ∧ ∃ h ∈ Set.Ioc (0:ℝ) 1,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ [NeZero n], ∀ z ∈ Set.Icc (0:ℝ) h,
        localBound (n := n) p W T z b (opt+3*ε) C Ψ := by
  obtain ⟨Ψ,hΨ,h,hh,hu⟩ := ho.support_interval H ht he
  obtain ⟨C,hC,hf⟩ := test_transport hΨ.ct he
  refine ⟨Ψ,hΨ,h,hh,C+costCoeff b (loadCap Q k T) ε,add_nonneg hC
    (costCoeff_nn _ _ he.le),?_⟩
  filter_upwards [hu,(repeats_limit hk T).eventually (ge_mem_nhds zero_lt_one)]
    with n hn hr _ z hz
  exact Selection.local_estimate H hk ht ⟨hz.1,hz.2.trans hh.2⟩ hr he hΨ.ct (hn z hz) (hf n)

end
end Selection

