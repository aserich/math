module
public import ModuleSAT.RingModel

@[expose] public section
namespace ModuleSAT
open Filter Topology
noncomputable section

variable {F G : Type} [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G]
  {p : Dist (G →+ F)} {q : Dist F} {k : ℕ}

def atIncidence (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ → ℕ,
    ((∀ᶠ n in atTop, k * ((M n:ℝ)/(n+1)) < b - ε) →
      Tendsto (fun n => satProb p q k (n+1) (M n)) atTop (𝓝 1)) ∧
    ((∀ᶠ n in atTop, b + ε < k * ((M n:ℝ)/(n+1))) →
      Tendsto (fun n => satProb p q k (n+1) (M n)) atTop (𝓝 0))

theorem fixed_margin (hk : 3 ≤ k) (hc' : ∀ z, targets p q k z ≠ ⊥) (hp : 0 < critical p q k) :
    0 < k * critical p q k ∧ atIncidence p q k (k * critical p q k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let t := critical p q k
  refine ⟨mul_pos hk' hp,fun ε he M => ⟨?_,?_⟩⟩
  · intro hm
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hp (show ((k:ℝ)*t-ε)/k < t by
      rw [div_lt_iff₀ hk',mul_comm t];exact sub_lt_self _ he))
    have h := count_density (lt_of_le_of_lt (le_max_left _ _) hs).le
    have hu := below_threshold hc' hk h hs'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds
    · have h' := (h.next.const_mul (k:ℝ)).eventually_const_lt (show (k:ℝ)*t-ε < k*s by
        rw [mul_comm (k:ℝ) s,← div_lt_iff₀ hk']
        exact lt_of_le_of_lt (le_max_right _ _) hs)
      filter_upwards [hm,h'] with n hn hn'
      apply sat_antitone
      exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right (show (0:ℝ)<n+1 by positivity)).mp
        (le_of_mul_le_mul_left (hn.trans hn').le hk'))
    exact Eventually.of_forall fun _ => by rw [satProb_eq];exact chance_le _ _
  intro hm
  obtain ⟨s,hs,hs'⟩ := exists_between (show t < ((k:ℝ)*t+ε)/k by
    rw [lt_div_iff₀ hk',mul_comm t];exact lt_add_of_pos_right _ he)
  have h := count_density (hp.trans hs).le
  have hu := above_threshold hc' hk h hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => sat_nonneg _ _ _ _
  have h' := (h.next.const_mul (k:ℝ)).eventually_lt_const (show (k:ℝ)*s < k*t+ε by
    rw [mul_comm (k:ℝ) s,← lt_div_iff₀ hk'];exact hs')
  filter_upwards [hm,h'] with n hn hn'
  apply sat_antitone
  exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right (show (0:ℝ)<n+1 by positivity)).mp
    (le_of_mul_le_mul_left (hn'.trans hn).le hk'))

end
end ModuleSAT

namespace ModuleSAT.FiniteRing
open Filter Topology
noncomputable section

variable {R : Type} [CommRing R] [Fintype R] (P Q : Dist R) (k : ℕ)

/-- Incidences per variable. The argument n indexes systems with n+1 variables. -/
def transition (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ → ℕ,
    ((∀ᶠ n in atTop, k * ((M n:ℝ)/(n+1)) < b - ε) →
      Tendsto (fun n => probability P Q k (n+1) (M n)) atTop (𝓝 1)) ∧
    ((∀ᶠ n in atTop, b + ε < k * ((M n:ℝ)/(n+1))) →
      Tendsto (fun n => probability P Q k (n+1) (M n)) atTop (𝓝 0))

/-- The product-law conclusion of Conjecture 1.11, with the exponent computed
    by the minimum finite obstruction test in RingModel. -/
theorem sharp (hk : 3 ≤ k) (hc : A2 P Q k) (ha : alpha P Q k = 1) :
    0 < beta P Q k ∧ transition P Q k (beta P Q k) := by
  have hp := (positive P Q k hk hc).mpr ha
  have hc' := (no_constant P Q k).mp hc
  rw [Statement.threshold_eq] at hp
  simp only [transition,probability_eq,Statement.probability_eq,beta,Statement.threshold_eq]
  exact fixed_margin hk hc' hp

end
end ModuleSAT.FiniteRing
