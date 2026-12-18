module
public import Selection.Convergence
public import Selection.EntropyLimit

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

namespace Statement

variable {X Q : Type} [Fintype X] [Fintype Q] {k : ℕ}

def shannon (p : Prob X) := -∑ i, p i * log (p i)

def correlation (q : Prob (Fin k → Q)) : ℝ := by
  classical
  exact (∑ i : Fin k, -∑ x : Q,
    let a := ∑ z : Fin k → Q, q z * (if z i = x then 1 else 0)
    a * log a) - shannon q

def loss (W : (Fin k → Q) → ℝ) (u : Fin k → Prob Q) :=
  let p : Prob (Fin k → Q) := ⟨fun z => ∏ i, u i (z i),
    fun z => Finset.prod_nonneg (fun i _ => (u i).2.1 _),
    by rw [← Fintype.prod_sum]; simp⟩
  test p correlation (fun z => p z * W z)

/-- Site uncertainty minus the expected dependence created at the factors. -/
def uncertainty (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Law Q) :=
  mean μ shannon - t * draws (mean μ) k (loss W)

def conditional (p : Prob Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (n : ℕ) :=
  let r : Prob (Fin n → Q) := ⟨fun z => ∏ i, p (z i),
    fun z => Finset.prod_nonneg (fun _ _ => p.2.1 _),
    by rw [← Fintype.prod_sum]; simp⟩
  poisson r (fun f => ((Fintype.card (Fin n):ℝ)*t / (Fintype.card (Fin n):ℝ)^k) *
    ∑ i : Fin k → Fin n, f fun z => W (z ∘ i)) (test r shannon) / n

theorem loss_eq {W : (Fin k → Q) → ℝ} (h : 0 ≤ W) : loss W = dependence W := by
  funext u
  change weighted (joint u) totalCorrelation ((joint u : (Fin k → Q) → ℝ) * W) = _
  rw [weighted_eq _ _ (mul_nonneg (joint u).nn h)]
  rfl

theorem conditional_eq (p : Prob Q) {W : (Fin k → Q) → ℝ} (h : 0 ≤ W)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    conditional p W t n = graphEntropy p W t n := by
  obtain ⟨_,hb,hw⟩ := finite_cap W h
  rw [graphEntropy,(graph_valid (V := Fin n) hb hw ht).update_test _ entropy_ct]
  unfold conditional poisson
  simp only [draws_eq]
  rfl

/-- The full entropy statement. See Statement.lean for the observation law,
    fixed point and averaging conventions. -/
theorem conditional_selection (p : Prob Q) (W : (Fin k → Q) → ℝ) (t : ℝ)
    (hW : ∀ z, 0 ≤ W z) (ht : 0 ≤ t) :
    ∃ μ : Law Q, fixed p W t μ ∧
      (∀ ν : Law Q, fixed p W t ν → uncertainty W t ν ≤ uncertainty W t μ) ∧
      Tendsto (conditional p W t) atTop (𝓝 (uncertainty W t μ)) := by
  unfold fixed inbox poisson uncertainty
  simp only [draws_eq,loss_eq (W := W) hW]
  obtain ⟨ν,hf,hm,hl⟩ := entropy_limit p (W := W) hW ht
  refine ⟨ν,hf,hm,hl.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact (conditional_eq p (W := W) hW ht n).symm

end Statement

end
end Selection

