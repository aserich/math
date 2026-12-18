module
public import Erasure.Hamming

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}
variable {g : Decode n d} {e : Prop}

def fail (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) (s : Mask n d) :=
  1-((hidden v w σ s).card:ℝ)⁻¹

def blockError (v : Fin k → Fin d) (w : Fin k → Fin m) (h : ε ∈ Probability) (n : ℕ) :=
  mean k d n h (fail v w)

theorem hidden_block (hx : x ∈ solutions v w σ) (y : Words n d) :
    Falls (y ∈ consistent v w σ (received x s))
      ((hidden v w σ s).card * fail v w σ s)
      (∑ z ∈ hidden v w σ s, miss (translate x z) y) := by
  have he (z) : miss (translate x z) y = 1 - if translate x y = z then (1:ℝ) else 0 := by
    have hh : translate x z = y ↔ translate x y = z := by
      constructor <;> intro t <;> rw [← t,sum_self]
    simp only [miss,hh];split <;> norm_num
  have hp := positive_card v w σ s
  rw [in_fibre hx]
  simp only [he,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq,fail,mul_sub,
    mul_inv_cancel₀ hp.ne']
  by_cases hh : translate x y ∈ hidden v w σ s
  · simp [hh,Falls]
  simp [hh,Falls]

theorem lift_Falls (g : Decode n d) (cost : Words n d → Words n d → ℝ)
    (h : ∀ x ∈ solutions v w σ, ∀ y, Falls (y ∈ consistent v w σ (received x s))
      ((hidden v w σ s).card*a) (∑ z ∈ hidden v w σ s, cost (translate x z) y)) :
    Falls (inside v w σ g) a (decoderRisk v w σ s g cost) := by
  have hp := positive_card v w σ s
  have hl := (prior v w σ).const ((hidden v w σ s).card*a)
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [average_hidden,← hl,Selection.Dist.E,Selection.Dist.E]
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ solutions v w σ
    · exact mul_le_mul_of_nonneg_left (h x hx _).1 ((prior _ _ _).nn x)
    simp [prior,lottery_at,hx]
  intro hg
  apply mul_left_cancel₀ hp.ne'
  rw [average_hidden,← hl,Selection.Dist.E,Selection.Dist.E]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ solutions v w σ
  · exact congrArg (_ * ·) ((h x hx _).2 (hg x hx s))
  simp [prior,lottery_at,hx]

theorem decoder_bounds (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k)
    (s : Mask n d) (g : Decode n d) :
    Falls (inside v w σ g) (freeCount v w σ s / 2) (decoderRisk v w σ s g mistakes) ∧
    Falls (inside v w σ g) (fail v w σ s) (decoderRisk v w σ s g miss) :=
  ⟨lift_Falls g _ (fun _ hx => hidden_cost hx),lift_Falls g _ (fun _ hx => hidden_block hx)⟩


end
end OnePool.Erasure
