module
public import Selection.Synergy
public import Selection.EntropyStatement

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k n : ℕ} {u : Fin k → Dist Q} {μ : Fin k → Trial Q}
  {W : (Fin k → Q) → ℝ} {a s t b : ℝ} {p : Dist Q} {ν : Trial Q}

/-- A constant intensity carries no label information. Its marginal KL
    from unit intensity is generally positive, even at finite size. -/
theorem constant_experiment (p : Dist Q) (k n : ℕ) [NeZero n] {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    let W := fun _ : Config Q k => c
    density p W t n = t * phi c ∧ graphEntropy p W t n = entropy p := by
  let W := fun _ : Config Q k => c
  obtain ⟨b,hb,h⟩ := finite_cap W (fun _ => hc)
  let L : Rate (Config Q n) := graphRate W t
  have he (q : Dist (Config Q n)) : gain L q = n*t * phi c := by
    have he (i : Links n k) : tupleTest W i = fun _ => c := rfl
    simp only [L,gain,graph_eq,Fintype.card_fin,Pi.smul_apply,smul_eq_mul,graphUnit,
      draw,ridge,he,q.const,Dist.const]
  have hx := (graph_valid (V := Fin n) hb h ht).cost_bounds (iid p n)
  change gain L _ ≤ cost (iid p n) L ∧ cost (iid p n) L ≤ av _ (gain L) at hx
  rw [funext he,av_const] at hx
  have hd : density p W t n = t * phi c := by
    change cost (iid p n) L / n = _
    rw [le_antisymm hx.2 hx.1,mul_assoc,mul_div_cancel_left₀ _ (cast_pos n).ne']
  refine ⟨hd,?_⟩
  rw [graph_entropy_eq p (W := W) (fun _ => hc) ht n,hd,known_graph]
  simp [tupleMean,W]

namespace Statement

theorem no_information (p : Prob Q) (k n : ℕ) [NeZero n] {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    let W := fun _ : Fin k → Q => c
    graph p W t n = t * (c * log c - c + 1) ∧ conditional p W t n = shannon p := by
  dsimp only
  rw [conditional_eq p (fun _ => hc) ht]
  unfold graph poisson
  simp only [draws_eq]
  exact constant_experiment p k n hc ht

end Statement

/-- Two independent fair bits. Either output of a noiseless equality test
    creates one bit of conditional dependence. The score for the 'equal'
    mark alone is half a bit, including both zero entries. -/
theorem equality_test :
    let u := Dist.uniform Bool
    let w := fun z : Bool × Bool => if z.1 = z.2 then (1:ℝ) else 0
    mixedDetail u u w = log 2 / 2 := by
  simp only [mixedDetail,detailA,detailB,Dist.prod_E,Dist.uniform_E,Fintype.sum_bool,
    Fintype.card_bool,Nat.cast_ofNat]
  norm_num [phi,Real.log_inv,Real.log_div]
  ring

end
end Selection

