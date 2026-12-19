module
public import Occupy.Circular

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] {w : C → ℕ} {k : ℕ}

def transferK (w : C → ℕ) (a b : C) := (w b:ℝ) - if a=b then (1:ℝ) else 0

theorem transfer_row (hw : ∑ c, w c = k) (a : C) :
    ∑ b, transferK w a b = (k:ℝ)-1 := by
  simp [transferK,sum_sub_distrib,← Nat.cast_sum,hw]

theorem chain_form (hw : ∑ c, w c = k) (n : ℕ) :
    ∃ r : ℝ, (k:ℝ)*r = ((k:ℝ)-1)^(n+1)-(-1:ℝ)^(n+1) ∧
    ∀ a b, chain (transferK w) n a b =
      r * w b + (if a=b then (-1:ℝ)^(n+1) else 0) := by
  induction n with
  | zero =>
    refine ⟨1,by ring,fun a b => ?_⟩
    rw [chain_start,transferK]
    split <;> ring
  | succ n ih =>
    obtain ⟨r,hr,h⟩ := ih
    refine ⟨((k:ℝ)-1)*r + (-1:ℝ)^(n+1),?_,fun a b => ?_⟩
    · rw [pow_succ _ (n+1),pow_succ _ (n+1)]
      linear_combination ((k:ℝ)-1)*hr
    rw [chain_step]
    simp_rw [h,mul_add,mul_ite,mul_zero]
    rw [sum_add_distrib,← sum_mul,transfer_row hw,Fintype.sum_ite_eq']
    rw [transferK,pow_succ _ (n+1)]
    split <;> ring

/-- Only the number of colors and their total multiplicity remain. -/
theorem color_trace (hw : ∑ c, w c = k) (l : ℕ) [NeZero l] :
    circular (transferK w) l =
      ((k:ℝ)-1)^l + ((Fintype.card C:ℝ)-1)*(-1:ℝ)^l := by
  cases l with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨r,hr,h⟩ := chain_form hw n
    rw [circular_chain]
    simp only [h,ite_true,sum_add_distrib,← mul_sum,← Nat.cast_sum,hw,
      sum_const,card_univ,nsmul_eq_mul]
    linarith
end
end Occupy
