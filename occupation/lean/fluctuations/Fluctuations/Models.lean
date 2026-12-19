module
public import Fluctuations.Statement
public import Planting.DualStatement

@[expose] public section
namespace Occupy.Statement
open Real Filter Topology MeasureTheory Occupy.Product Occupy.Dual
noncomputable section

/-- The window starts at length 2 for simple incidence graphs. -/
theorem incidence_product (r s d : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s)
    (hd : 2 ≤ d) (sub : (d:ℝ) < cutoff r s) :
    (sizes r s d).NeBot ∧
    ∃ μ : Measure Paths, IsProbabilityMeasure μ ∧ HasCounts μ d (r+s) 1 ∧
      ∃ W, Moments μ d (r+s) 1 W ∧ (∀ᵐ ω ∂μ, 0 < W ω) ∧
        ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) → (∀ x y, |f x - f y| ≤ |x-y|) →
          Tendsto (fun n => averageTest r s d n f) (sizes r s d) (𝓝 (∫ ω, f (W ω) ∂μ)) := by
  let P : Params r s d := ⟨hr,hs,hk,hd⟩
  obtain ⟨μ,hp,hμ⟩ := exists_process hd hk 1
  obtain ⟨W,hw⟩ := limit_product P sub hμ
  refine ⟨indices_ne P,μ,hp,hμ,W,hw,positive P sub hμ hw,?_⟩
  intro f hf hl
  have ht := limit_test hμ hd hk hw (fun _ : Fin 0 → ℕ => f) (fun _ => hf) (fun _ => hl)
  obtain ⟨z,hz,hg⟩ := graph_law P sub f hf hl
  rw [tendsto_nhds_unique hz ht] at hg
  exact hg

/-- For uniform simple hypergraphs, ordinary graphs omit an additional
cycle length because a double edge in the dual is a four-cycle. -/
theorem dual_product (r s d : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s)
    (hd : 2 ≤ d) (sub : (d:ℝ) < cutoff r s) :
    let k := r+s
    let h := if d = 2 then 2 else 1
    let U := fun m => families (m*k/d) m d k
    (orders r k d).NeBot ∧
    ∃ μ : Measure Paths, IsProbabilityMeasure μ ∧ HasCounts μ d k h ∧
      ∃ W, Moments μ d k h W ∧ (∀ᵐ ω ∂μ, 0 < W ω) ∧
        ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) → (∀ x y, |f x - f y| ≤ |x-y|) →
          Tendsto (fun m => av (U m) (fun E => f (factors r E / av (U m) (factors r))))
            (orders r k d) (𝓝 (∫ ω, f (W ω) ∂μ)) := by
  let P : Params r s d := ⟨hr,hs,hk,hd⟩
  obtain ⟨μ,hp,hμ⟩ := exists_process hd hk (if d = 2 then 2 else 1)
  obtain ⟨W,hw⟩ := limit_product P sub hμ
  obtain ⟨he,_,_,_,_,hu⟩ := dual_factors r s d hr hs hk hd
  refine ⟨he,μ,hp,hμ,W,hw,positive P sub hμ hw,?_⟩
  intro f hf hl
  have ht := limit_test hμ hd hk hw (fun _ : Fin 0 → ℕ => f) (fun _ => hf) (fun _ => hl)
  obtain ⟨z,hz,hg⟩ := hu sub f hf hl
  rw [tendsto_nhds_unique hz ht] at hg
  exact hg

end
end Occupy.Statement
