module
public import Planting.FamilyErrors

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

open Occupy.Dual

/-- Planting and overlap estimates on literal sets of edges.
The planted hypergraph has a marked factor before the mark is erased. -/
theorem dual_planting (r s d : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s)
    (hd : 2 ≤ d) (sub : (d:ℝ) < cutoff r s) :
    let k := r+s
    let F := orders r k d
    let U := fun m => pool m d k
    (∀ E : ∀ m, Family m → Prop,
      Tendsto (fun m => prob (U m) (E m)) F (𝓝 0) ↔
      Tendsto (fun m => planted r (U m) (E m)) F (𝓝 0)) ∧
    Tendsto (fun m => av (U m) (fun E => (rel r (U m) E)^2)) F
      (𝓝 (ratioConstant d k (start d))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ᶠ m in F,
      prob (U m) (fun E => factors r E = 0 ∨
        B < |log (factors r E) - log (av (U m) (factors r))|) < ε) ∧
    (∀ t : ℝ, 0 < t →
      let E := fun m (G : Family m) => t ≤ factorError r k G ∨ t ≤ edgeError r k G
      Tendsto (fun m => prob (U m) (E m)) F (𝓝 0) ∧
      Tendsto (fun m => planted r (U m) (E m)) F (𝓝 0)) := by
  let P : Params r s d := ⟨hr,hs,hk,hd⟩
  refine ⟨dual_contiguous P sub,dual_second P sub,fun _ hε => dual_log_tight P sub hε,?_⟩
  intro t ht
  let E := fun m (G : Family m) => t ≤ factorError r (r+s) G ∨ t ≤ edgeError r (r+s) G
  have he : Tendsto (fun m => prob (pool m d (r+s)) (E m)) (orders r (r+s) d) (𝓝 0) := by
    refine on_orders P (fun n m => prob (families n m d (r+s)) (E m)) ?_
    refine (pass P _ (typical_pairs P sub ht)).congr fun X => ?_
    rw [prob,prob,← forget X]
    apply av_congr
    intro e hh
    simp only [E, over_pairs X hh,over_edges X hh]
    by_cases h : t ≤ pairError r e ∨ t ≤ siteError r e <;> simp [h]
  exact ⟨he,(dual_contiguous P sub E).mp he⟩

/-- Relative counts of factors of two prescribed degrees on one uniform
hypergraph approach one another in mean square. -/
theorem dual_same_instance (r s r' s' d : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hr' : 0 < r') (hs' : 0 < s') (hk : 3 ≤ r+s) (hd : 2 ≤ d) (eql : r+s = r'+s')
    (sub : (d:ℝ) < cutoff r s) (sub' : (d:ℝ) < cutoff r' s') :
    let k := r+s
    let F := orders r k d ⊓ orders r' k d
    let U := fun m => pool m d k
    F.NeBot ∧ Tendsto (fun m => diffSq r r' (U m)) F (𝓝 0) ∧
    Tendsto (fun m => tv r r' (U m)) F (𝓝 0) ∧
    (∀ η : ℝ, 0 < η → Tendsto (fun m => prob (U m) (fun E => rel r' (U m) E = 0 ∨
      η ≤ |rel r (U m) E / rel r' (U m) E - 1|)) F (𝓝 0)) := by
  let P : Params r s d := ⟨hr,hs,hk,hd⟩
  let Q : Params r' s' d := ⟨hr',hs',hk.trans_eq eql,hd⟩
  exact ⟨joint_orders P.hd _ _ _,dual_same P Q eql sub sub',dual_tv P Q eql sub sub',
    fun _ hη => dual_ratio P Q eql sub sub' hη⟩

end
end Occupy.Statement
