module
public import Incidence.Fibre

@[expose] public section
open Real Finset Filter Topology Selection
open scoped Classical
noncomputable section
namespace Codes.Parallel
variable {n : ℕ}


def compose (e : Shuffle n) : Shuffle n ≃ Shuffle n where
  toFun t := e.symm.trans t
  invFun u := e.trans u
  left_inv t := by ext; simp
  right_inv t := by ext; simp

def observed (q : Shuffle n → Selection.Dist (Word n)) : ℝ :=
  (Selection.Dist.uniform (Shuffle n × Shuffle n)).E
    fun t => entropy (mixed (compose t.1 t.2) (q (compose t.1 t.2))) / log 2

theorem bounded (q : Shuffle n → Selection.Dist (Word n)) :
    observed q ∈ Set.Icc (n - meanCycles n : ℝ) n := by
  let R := Selection.Dist.uniform (Shuffle n)
  let f (e : Shuffle n) := entropy (mixed e (q e)) / log 2
  have he : observed q = R.E f := by
    have hu : Selection.Dist.uniform (Shuffle n × Shuffle n) = R.prod R := by
      apply Selection.Dist.ext
      intro i
      rw [Selection.Dist.prod_apply]
      change (↑(Fintype.card (Shuffle n × Shuffle n)) : ℝ)⁻¹ = _⁻¹ * _⁻¹
      simp [Fintype.card_prod]
    rw [observed,hu,Selection.Dist.prod_E]
    change R.E (fun u => R.E (f ∘ compose u)) = R.E f
    simp only [R,Selection.Dist.uniform_comp,Selection.Dist.const]
  rw [he]
  refine ⟨?_,(R.mono (g:=fun _ => (n:ℝ)) fun i => (syndrome_entropy i (q i)).2).trans_eq
    (R.const _)⟩
  have h := R.mono (f:=fun i => (n:ℝ) - cycles i) (g:=f)
    fun i => (syndrome_entropy i (q i)).1
  rwa [R.sub,R.const] at h

/-- Squeeze for the entropy after taking the conditional expectation over
local reports. No product assumption on the posterior given these reports. -/
theorem direct {h : ℝ} {a : ℕ → ℝ}
    (br : ∀ n, a n ∈ Set.Icc (n - meanCycles n : ℝ) n) :
    Tendsto (fun n => (n * (1+h) - a n) / (2*n)) atTop (𝓝 (h/2)) := by
  have hu : Tendsto (fun n : ℕ => h/2 + meanCycles n/n/2) atTop (𝓝 (h/2)) := by
    simpa using (tendsto_const_nhds (x:=h/2)).add (sublinear.div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity)]
    linarith [(br n).2]
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by positivity
  field_simp
  linarith [(br n).1]

end Codes.Parallel
