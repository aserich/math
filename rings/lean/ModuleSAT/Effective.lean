module
public import ModuleSAT.Bracket
public import ModuleSAT.Statement

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

namespace Statement
variable {G F : Type} [AddCommGroup G] [AddCommGroup F] {k : ℕ}

theorem simplex [Finite G] [Finite F] (w : Marks G F k) {t : ℝ} (ht : 0 ≤ t) :
    IsGreatest (Set.range (fun μ =>
      score w t 0 μ - exp (t*k) * ((∑ U, |update w t 0 μ U - μ U|) / 2) * log (Nat.card G)))
      (maximum w t) := by
  rw [maximum_eq _ ht];exact penalty_exact w ht

theorem finite_grid [Finite G] [Finite F] (w : Marks G F k) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) [NeZero n] :
    maximum w t ∈ Set.Icc (gridValue w t n) (gridValue w t n + meshError G F k t n) := by
  rw [maximum_eq _ ht];exact grid_enclosure w ht n

variable [Fintype G] [Fintype F] {p : Dist (G →+ F)} {q : Dist F}

theorem next_cut (hc : ∀ z, H p q k z ≠ ⊥) (hk : 3 ≤ k)
    {l : ℕ} {a b : ℝ} (h : ThresholdBracket p q k l a b) :
    ∀ᶠ n in atTop, certAbove p q k (third b a) n ∨
      certBelow p q k (third a b) (third b a) n :=
  certificate_eventually hc hk (by unfold third;linarith [h.geom.1,h.geom.2.1])
    (by unfold third;linarith [h.geom.2.1])

/-- Every refinement succeeds, and either certified choice encloses
    the exact threshold. The comparisons are strict. -/
theorem effective (hc : ∀ z, H p q k z ≠ ⊥) (hk : 3 ≤ k) (l : ℕ) :
    (∃ a b, ThresholdBracket p q k l a b) ∧
    ∀ a b, ThresholdBracket p q k l a b →
      threshold p q k ∈ Set.Icc a b ∧ b-a = (2/3:ℝ)^l * Nat.card G := by
  refine ⟨?_,fun a b h => ⟨by rw [threshold_eq];exact h.sound hc hk,h.geom.2.2⟩⟩
  induction l with
  | zero => exact ⟨_,_,.start⟩
  | succ l ih =>
    obtain ⟨a,b,h⟩ := ih
    obtain ⟨n,he|he⟩ := (next_cut hc hk h).exists
    · exact ⟨_,_,.left h he⟩
    exact ⟨_,_,.right h he⟩

theorem arbitrary_precision (hc : ∀ z, H p q k z ≠ ⊥) (hk : 3 ≤ k)
    {ε : ℝ} (he : 0 < ε) :
    ∃ l a b, ThresholdBracket p q k l a b ∧ threshold p q k ∈ Set.Icc a b ∧ b-a < ε := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 2/3 by norm_num)
    (by norm_num)).mul_const (Nat.card G:ℝ)
  rw [zero_mul] at hh
  obtain ⟨l,hl⟩ := (hh.eventually_lt_const he).exists
  obtain ⟨⟨a,b,h⟩,hu⟩ := effective hc hk l
  exact ⟨l,a,b,h,(hu _ _ h).1,(hu _ _ h).2.trans_lt hl⟩

end Statement

end
end ModuleSAT

