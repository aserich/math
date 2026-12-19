module
public import Planting.Mean

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

open Occupy.Dual

/-- Uniform *simple* hypergraphs with m named vertices and n = mk/d edges.
Every sampled edge is a d-subset. The r-factors are subsets of the resulting
family with every vertex in exactly r edges. All limits run over d ∣ mk and
d ∣ mr. The product test omits two lengths for ordinary graphs. -/
theorem dual_factors (r s d : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) (hd : 2 ≤ d) :
    let k := r+s
    let n := fun m => m*k/d
    let U := fun m => families (n m) m d k
    let μ := fun m => av (U m) (factors r)
    let F := orders r k d
    F.NeBot ∧ (∀ᶠ m in F, (U m).Nonempty ∧ 0 < μ m) ∧
    Tendsto (fun m => μ m / exp (n m * entropy r s d)) F
      (𝓝 (exp (if d = 2 then 1/4 else (d-1:ℝ)/2) * √(d:ℝ))) ∧
    (cutoff r s < d → Tendsto (fun m => prob (U m) (fun E => 0 < factors r E)) F (𝓝 0)) ∧
    ((d:ℝ) < cutoff r s → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m => prob (U m) (fun E => 0 < factors r E ∧
        |log (factors r E) / n m - entropy r s d| < ε)) F (𝓝 1)) ∧
    ((d:ℝ) < cutoff r s → ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) →
      (∀ x y, |f x - f y| ≤ |x-y|) →
      ∃ z, Tendsto (fun L => finiteLaw d k (if d = 2 then 2 else 1) L
        (fun _ : Fin 0 → ℕ => f)) atTop (𝓝 z) ∧
      Tendsto (fun m => av (U m) (fun E => f (factors r E / μ m))) F (𝓝 z)) := by
  let P : Params r s d := ⟨hr,hs,hk,hd⟩
  refine ⟨order_ne P.hd _ _,sample P,first_mean P,?_,?_,?_⟩
  · intro h
    exact on_orders P (fun n m => prob (families n m d (r+s)) (fun E => 0 < factors r E))
      (Occupy.Dual.above P h)
  · intro h ε hε
    exact on_orders P (fun n m => prob (families n m d (r+s)) (fun E => 0 < factors r E ∧
      |log (factors r E) / n - entropy r s d| < ε)) (below P h hε)
  intro h f hf hl
  obtain ⟨z,hz,hg⟩ := retained_law P h f hf hl
  refine ⟨z,hz,on_orders P (fun n m => av (families n m d (r+s))
    (fun E => f (factors r E / av (families n m d (r+s)) (factors r)))) ?_⟩
  refine hg.congr fun X => ?_
  rw [← average_eq]
  exact counts_eq X (fun z => f (z / av (keep X) (Z X)))

end
end Occupy.Statement
