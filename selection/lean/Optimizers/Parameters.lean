module
public import Optimizers.Unique

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable [DecidableEq Q] {θ : ℝ}

theorem admissible (hq : 2 ≤ Fintype.card Q) (hk : 2 ≤ k)
    (hl : -1 / ((Fintype.card Q:ℝ)^(k-1)-1) < θ) (hu : θ < 1) :
    (∀ x, 0 < table Q k θ x) ∧ θ^2 < 1 := by
  let D := (Fintype.card Q:ℝ)^(k-1)-1
  have hd : 1 ≤ D := by
    have hc : (2:ℝ) ≤ (Fintype.card Q:ℝ) := by exact_mod_cast hq
    have he := pow_le_pow_right₀ (show (1:ℝ) ≤ Fintype.card Q by linarith)
      (show 1 ≤ k-1 by omega)
    rw [pow_one] at he
    unfold D
    linarith
  have hp : 0 < D := by linarith
  change -1 / D < θ at hl
  have hm : -1 < θ := lt_of_le_of_lt (by rw [le_div_iff₀ hp]; linarith) hl
  refine ⟨fun x => ?_,by nlinarith⟩
  unfold table
  split
  · rw [mul_one]
    change 0 < 1 + θ*D
    linarith [(div_lt_iff₀ hp).mp hl]
  · simp
    linarith

end
end Selection.Optimizers
