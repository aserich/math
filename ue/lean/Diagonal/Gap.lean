module
public import UE.Statement

@[expose] public section
namespace UE.Diagonal
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}

/-- A single shifted square suffices for all alphabet sizes, including two. -/
theorem heavy (P : UE.Dist A) (a : A) (hq : 2 ≤ Fintype.card A) (ha : 5/6 ≤ P a) :
    (Fintype.card A:ℝ)⁻¹ + 2/9 ≤ collision P := by
  let c := (Fintype.card A:ℝ)⁻¹
  have hc : c ≤ 1/2 := by
    rw [show c = 1 / (Fintype.card A:ℝ) by simp [c]]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  have he : c^2 * Fintype.card A = c := by
    have hh : 0 < (Fintype.card A:ℝ) := by exact_mod_cast (show 0 < Fintype.card A by omega)
    unfold c
    field_simp
  have hh : 2/3 ≤ P a - c/3 := by linarith
  have hn := single_le_sum (f := fun b => (P b - c/3)^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)
  have heq : (∑ b, (P b - c/3)^2) = collision P - 5*c/9 := by
    rw [collision_sq]
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← Finset.sum_mul,← Finset.mul_sum,P.one]
    linarith only [he]
  rw [heq] at hn
  change c + 2/9 ≤ _
  nlinarith only [hn,hh,hc]

/-- Dominating the gap of any event costs exactly half the l1 distance. -/
theorem event_gap (P Q : UE.Dist A) (E : A → Prop) :
    chance P E - chance Q E ≤ diff P Q / 2 := by
  classical
  have he : ∑ a, (2 * (P a * mask (E a) - Q a * mask (E a)) - (P a - Q a)) ≤
      ∑ a, |P a - Q a| := by
    apply sum_le_sum
    intro a _
    by_cases h : E a
    · rw [keep h]
      linarith only [le_abs_self (P a - Q a)]
    rw [drop h]
    linarith only [neg_le_abs (P a - Q a)]
  rw [sum_sub_distrib,← Finset.mul_sum, sum_sub_distrib, sum_sub_distrib,P.one,Q.one] at he
  unfold chance UE.Dist.E diff
  linarith only [he]

variable [Nonempty V]

theorem read (z : V → A) :
    (iid (uniformLaw V) 2).E (fun I => mask (z (I 0) = z (I 1))) = collision (empirical z) := by
  simp only [iid_succ, Fin.cons_zero, Fin.cons_one, Dist.const,
    collision, empirical, Dist.image_E]

end
end UE.Diagonal
