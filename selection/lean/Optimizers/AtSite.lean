module
public import Optimizers.AtCenter

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

def cap (L : Rate Q) (k : ℕ) (T : ℝ) := mass L + loadCap Q k T

theorem cap_bound (L : Rate Q) [NeZero n] (W : Config Q k → ℝ) (ht : 0 ≤ T)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hr : repeats k T n ≤ 1) :
    mass (L + side Q z) + earlier k T n * k + mass (restRate n W T) ≤ cap L k T := by
  rw [cap,loadCap,mass_add,side_mass,rest_mass,add_assoc (mass L),add_assoc (mass L)]
  apply add_le_add le_rfl
  exact add_le_add (add_le_add (mul_le_of_le_one_left (by positivity) hz.2)
    (mul_le_mul_of_nonneg_right (earlier_mem _ _ ht).2 (by positivity))) hr

def localAt (L : Rate Q) [NeZero n] (p : Dist Q) (W : Config Q k → ℝ)
    (T z b opt C : ℝ) (Ψ : Statistic Q) :=
  ∀ q : Dist (Config Q n),
    addCost p (addition n W T (L + side Q z)) q ≤
      opt + addTest p (addition n W T (L + side Q z)) Ψ q +
      correction k T n * energy W (empirical q) +
      C * (1/((n:ℝ)+1) + bridgeRoot W b (cap L k T) T (repeats k T n) q)

theorem local_core (l₀ : Valid L b) [NeZero n] (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (hz : z ∈ Set.Icc (0:ℝ) 1) (hr : repeats k T n ≤ 1)
    (he : 0 < ε) (hΨ : Continuous Ψ) (hu : UpperAt L p W (earlier k T n) z Ψ (opt + ε))
    (hf : ∀ {q : Dist (Config Q n)} {P : Rate (Copies Q n)} {b B D : ℝ},
      Bridge P q b B D → ∀ p : Dist Q,
      av (update p (pull P Sum.inr)) (atLaw Ψ (empirical q)) ≤
      av (update (adjoin p q) (pull P Sum.inl)) (inspect Ψ 0) +
      ε + C * (1/((n:ℝ)+1) + √D)) :
    localAt L (n := n) p W T z b (opt+3*ε) (C + costCoeff b (cap L k T) ε) Ψ := by
  intro q
  have hs := earlier_mem k n ht
  have l := l₀.plus (side_valid Q H.high hz.1)
  have u := H.rest_valid hk ht n
  have h := H.bridge hs l u q (cap_bound L W ht hz hr)
  have hc := h.cost_le p he
  have htest := hf h p
  rw [paired_actual,paired_predicted_cost H hs.1 l u,rest_mass] at hc
  rw [paired_actual,paired_predicted_test H hs.1 l u _ _ (atLaw_ct hΨ _),rest_mass] at htest
  have hx := hu (empirical q)
  have hh := H.energy_correction hk ht q
  have hnn := mul_nonneg (costCoeff_nn b (cap L k T) he.le)
    (show (0:ℝ) ≤ 1/((n:ℝ)+1) by positivity)
  unfold value evalStat at hx
  unfold predicted at hc
  unfold addCost addTest addition bridgeRoot
  linarith

theorem local_L (l₀ : Valid L b) (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (ho : Optimum p W T L opt) (he : 0 < ε) :
    ∃ Ψ : Statistic Q, Centered Ψ ∧ ∃ h ∈ Set.Ioc (0:ℝ) 1,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ [NeZero n], ∀ z ∈ Set.Icc (0:ℝ) h,
        localAt L (n := n) p W T z b (opt+3*ε) C Ψ := by
  obtain ⟨Ψ,hΨ,h,hh,hu⟩ := upper_interval l₀ H ht ho he
  obtain ⟨C,hC,hf⟩ := test_transport hΨ.ct he
  refine ⟨Ψ,hΨ,h,hh,C+costCoeff b (cap L k T) ε,add_nonneg hC
    (costCoeff_nn _ _ he.le),?_⟩
  filter_upwards [hu,(repeats_limit hk T).eventually (ge_mem_nhds zero_lt_one)]
    with n hn hr _ z hz
  exact local_core l₀ H hk ht ⟨hz.1,hz.2.trans hh.2⟩ hr he hΨ.ct (hn z hz) (hf n)

end
end Selection.Optimizers
