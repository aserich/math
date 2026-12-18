module
public import Optimizers.EveryProbe

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ}

namespace Statement
open Selection.Statement

def Maximizes (p : Dist Q) (W : Config Q k → ℝ) (t : ℝ) (μ : Trial Q) : Prop :=
  fixed p W t μ ∧ ∀ ν, fixed p W t ν → J p W t ν ≤ J p W t μ

theorem all_probes (p : Dist Q) (W : Config Q k → ℝ) (t : ℝ)
    (hw : ∀ i, 0 < W i) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    ∃! μ, Maximizes p W t μ ∧ ∀ ν, Maximizes p W t ν →
      ∀ v : Q → ℝ, 0 ≤ v → probe ν v ≤ probe μ v := by
  obtain ⟨a,b,H,ha⟩ := open_window hw
  obtain ⟨μ,hm,h⟩ := distinguished H ha hk ht (optimum H ht p).1
  unfold Maximizes
  simp_rw [← attains_iff H ht]
  refine ⟨μ,⟨hm.1,fun ν hn _ hv => everywhere H ha hk ht hm hn hv⟩,?_⟩
  rintro ν ⟨hn,hc⟩
  exact h ν ⟨hn,fun ρ hr v hv => hc ρ hr v (fun i => H.pos.le.trans (hv i).1)⟩

theorem regular (p : Dist Q) (W : Config Q k → ℝ) (hw : ∀ i, 0 < W i) :
    (∀ t, 0 ≤ t → Tendsto (graph p W t) atTop (𝓝 (profile p W t))) ∧
    ConvexOn ℝ (Set.Ici 0) (profile p W) ∧
    {t | 0 < t ∧ ¬ DifferentiableAt ℝ (profile p W) t}.Countable := by
  obtain ⟨a,b,H⟩ := has_window hw
  exact ⟨fun _ ht => (optimum H ht p).2,convex H p,kinks H p⟩

theorem uniqueness (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (k : ℕ) (θ : ℝ) (hq : 2 ≤ Fintype.card Q) (hk : 2 ≤ k)
    (hl : -1 / ((Fintype.card Q:ℝ)^(k-1)-1) < θ) (hu : θ < 1) (hz : θ ≠ 0) :
    let p := Dist.uniform Q
    let W := table Q k θ
    (∀ t, 0 < t → (DifferentiableAt ℝ (profile p W) t ↔
      ∃! μ, Maximizes p W t μ)) ∧
    {t | 0 < t ∧ ¬ ∃! μ, Maximizes p W t μ}.Countable := by
  obtain ⟨hp,hs⟩ := admissible hq hk hl hu
  obtain ⟨a,b,H,ha⟩ := open_window hp
  have he (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ
      (profile (Dist.uniform Q) (table Q k θ)) t ↔
      ∃! μ, Maximizes (Dist.uniform Q) (table Q k θ) t μ := by
    unfold Maximizes
    simp_rw [← attains_iff H ht.le]
    exact one_law H ha hk ht hz hs
  refine ⟨he,?_⟩
  apply Set.Countable.mono _ (kinks H (Dist.uniform Q))
  intro t ht
  exact ⟨ht.1,fun hd => ht.2 ((he t ht.1).mp hd)⟩

end Statement

end
end Selection.Optimizers
