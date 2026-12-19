module
public import ModuleSAT.Onset

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Fintype G] [Fintype F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}
  {Y : G → AddSubgroup F}
  {q : Dist F} {Z : Batch G F k n m}

/-- The finite criterion for positive density. -/
def linearCase (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) :=
  ∃ z J, Attainable p J ∧ targets p q k z ≤ J

theorem sparse_mean [NeZero n] (hA : Attainable p J) (hh : H ≤ J) (ha : (m:ℝ) < δ * n) :
    (draws (iid p k) n m).E (deficit H) ≤
      chance (draws (iid p k) n m) (fun Z => ¬ sparseGraph δ Z) * (m * hsize H) := by
  rw [chance,← Dist.right]
  apply on_pos
  intro Z hZ
  by_cases hs : sparseGraph δ Z
  · rw [drop (not_not.mpr hs),zero_mul]
    refine ((deficit_zero _ _).mpr (reach_all hZ hA hh hs ?_)).le
    have hc := (misses (mat Z).range J).card_le_univ
    rw [Fintype.card_fin] at hc
    exact not_le.mpr ((Nat.cast_le.mpr hc).trans_lt ha)
  rw [keep hs,one_mul]
  exact deficit_le _ _

theorem pressure_sparse (hk : 3 ≤ k) (hA : Attainable p J) (hh : H ≤ J)
    (ht : 0 ≤ t) (hu : t < 1) (hr : t < stopRadius k 1) :
    pressure (iid p k) H t = 0 := by
  have h := count_density ht
  have he := (stop_limit (iid p k) hk h hu).mul (h.next.mul_const (hsize H))
  refine le_antisymm ?_ (pressure_nn _ _ ht)
  apply le_of_tendsto_of_tendsto (deficit_mean (iid p k) H h) (show Tendsto _ _ _ from he)
  filter_upwards [h.next.eventually_lt_const hr] with n hn
  rw [← Nat.cast_succ,div_lt_iff₀ (by positivity)] at hn
  rw [← Nat.cast_succ,div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sparse_mean hA hh hn) (by positivity)

theorem pressure_needs_common (hk : 3 ≤ k) (ht : 0 < t)
    (hz : pressure (iid p k) H t = 0) : ∃ J, Attainable p J ∧ H ≤ J := by
  have h := half_pos ht
  have he := available p hk (count_density h.le) h span_thin (half_lt_self ht) hz one_pos
  obtain ⟨n,hn⟩ := ((show Tendsto _ _ _ from he).eventually_lt_const one_pos).exists
  by_contra hh
  apply hn.ne
  apply Dist.supported
  exact fun _ _ J hJ hu => (hh ⟨J,hJ,hu⟩).elim

theorem critical_positive (hc : ∀ z, targets p q k z ≠ ⊥) (hk : 3 ≤ k) :
    0 < critical p q k ↔ linearCase p q k := by
  constructor
  · intro ht
    obtain ⟨z,hz⟩ := (critical_mem hc).2
    exact ⟨z,pressure_needs_common hk ht hz⟩
  rintro ⟨z,J,hA,hh⟩
  obtain ⟨s,hs,hu⟩ := exists_between (lt_min one_pos (radius_pos hk 1))
  exact hs.trans_le (le_csSup (rates_bounded hc) ⟨hs.le,z,
    pressure_sparse hk hA hh hs.le (lt_min_iff.mp hu).1 (lt_min_iff.mp hu).2⟩)

end
end ModuleSAT

