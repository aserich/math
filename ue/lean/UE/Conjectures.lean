module
public import Diagonal.Statement
public import UE.AllModels
public import UE.SampledLocations
public import UE.DegreeConvention

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

variable {A M : Type} [Fintype A] [Fintype M] [DecidableEq A] [Nonempty A]

/-- Corollary 3 with both inequalities in the order of the display. -/
theorem Statement.agreement (W : Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (ha : density k z < a)
    (hc : ∃ c, W.common c) (hq : 2 ≤ Fintype.card A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a*n ≤ (m:ℝ) → ∀ d,
      probability W.law W.test d n m (fun D => ¬(D.Nonempty ∧
        diagonalFrequency D - 1/(Fintype.card A:ℝ) ≤ averageTV D 2 ∧
        2/9 ≤ diagonalFrequency D - 1/(Fintype.card A:ℝ))) ≤ δ := by
  filter_upwards [Diagonal.separation W hk hz he ha hc hq hδ,eventually_ge_atTop k] with n hh hn'
  have : NeZero n := ⟨by omega⟩
  intro m hm d
  rw [← read_event,finite_event _ _ hn']
  refine le_trans (chance_mono _ ?_) (hh (Fintype.card_fin n) hm (style d))
  intro X hx h
  obtain ⟨hp,heq,_⟩ := h
  have hb := Diagonal.diagonal_gap W X
  rw [← frequency hp] at heq hb
  rw [finite_error hp,distanceToFlat,Fintype.card_fin] at hb
  rw [pool_size,Nat.cast_pos,card_pos] at hp
  rw [one_div] at hx
  exact hx ⟨hp,hb,by linarith⟩

namespace Predicate

theorem clause_density (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) :
    sInf (degrees k) / k = density k z := by
  rw [gao_morrison hk hz he,mul_comm,mul_div_cancel_right₀ _ (by
    exact_mod_cast (show k ≠ 0 by omega))]
  rfl

/-- Fixed gaps in the mean-degree convention, with the full ordered mark law
and no structural assumption on its support. -/
theorem threshold_degrees (W : Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (hc : ¬∃ v, W.common v)
    (hε : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      ((m:ℝ) ≤ (sInf (degrees k)/k-ε)*n →
        Partial.models (Partial.forget W) n m (fun D => ¬D.Nonempty) δ) ∧
      ((sInf (degrees k)/k+ε)*n ≤ (m:ℝ) →
        Partial.models (Partial.forget W) n m Finset.Nonempty δ) := by
  rw [clause_density hk hz he]
  have hr := density_pos (by omega : 0 < k) hz
  have hl : max 0 (density k z-ε) < density k z := max_lt hr (by linarith)
  filter_upwards [Partial.threshold W hk hz he hc (le_max_left ..) hl
    (by linarith : density k z < density k z+ε) hd] with n hh
  intro m
  exact ⟨fun hm => (hh m).1 (hm.trans (mul_le_mul_of_nonneg_right
    (le_max_right ..) (Nat.cast_nonneg _))), (hh m).2⟩

/-- The probability in Gao–Morrison (2) for independent uniform locations
and any prescribed word. The fallback distribution on an empty instance has
vanishing weight by the lower theorem. -/
theorem two_location_limit (W : Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (hε : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (m:ℝ) ≤ (sInf (degrees k)/k-ε)*n →
      ∀ w : Config A 2, |(law W .distinct V m).E
        (fun X => (iid (uniformLaw V) 2).E (fun I => answers W X I w))
          - 1/(Fintype.card A:ℝ)^2| ≤ δ := by
  rw [clause_density hk hz he,one_div]
  have hl : max 0 (density k z-ε) < density k z :=
    max_lt (density_pos (by omega : 0 < k) hz) (by linarith)
  filter_upwards [averaged_words W hk hz he (le_max_left ..) hl 2 hd] with n hh
  intro V _ _ _ hv m hm w
  exact hh hv (hm.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)))
    .distinct w


omit [Nonempty A] in
theorem diagonal_sum (P : UE.Dist (Config A 2)) :
    chance P (fun u => u 0 = u 1) = ∑ a, P (fun _ => a) := by
  have hh (u : Config A 2) : mask (u 0 = u 1) = ∑ a : A, mask (u = fun _ => a) := by
    have hc (a : A) : u = (fun _ => a) ↔ u 0 = a ∧ u 1 = a := by
      refine ⟨fun h => ⟨congrFun h 0,congrFun h 1⟩,?_⟩
      rintro ⟨h0,h1⟩; funext i; fin_cases i <;> assumption
    simp only [hc,mask_and]
    rw [sum_eq_single (u 0),keep rfl,one_mul,eq_comm (a := u 0)]
    · intro a _ ha; rw [drop ha.symm,zero_mul]
    · simp
  rw [chance]
  simp only [hh,Dist.sum]
  exact sum_congr rfl fun a _ => by simp [Dist.E,mask_def]

theorem separated_word {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (W : Rules A M k) (X : Sample V M m k)
    (h : (Fintype.card A:ℝ)⁻¹ + 2/9 ≤ equalityRate W X) :
    ∃ a : A, 1/(Fintype.card A:ℝ)^2 + 2/(9*Fintype.card A) ≤
      (iid (uniformLaw V) 2).E (fun I => answers W X I (fun _ => a)) := by
  simp only [equalityRate,diagonal_sum, Dist.sum] at h
  by_contra! h'
  have hl := sum_lt_sum_of_nonempty univ_nonempty (fun a _ => h' a)
  rw [sum_const,card_univ,nsmul_eq_mul] at hl
  have : (Fintype.card A:ℝ) * (1/(Fintype.card A:ℝ)^2 + 2/(9*Fintype.card A)) =
      (Fintype.card A:ℝ)⁻¹ + 2/9 := by field_simp
  rw [this] at hl
  exact h.not_gt hl

theorem two_location_gap (W : Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (hc : ∃ c, W.common c)
    (hq : 2 ≤ Fintype.card A) (hε : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (sInf (degrees k)/k+ε)*n ≤ (m:ℝ) →
      chance (law W .distinct V m) (fun X => ¬(0 < found W X ∧
        ∃ a : A, 1/(Fintype.card A:ℝ)^2 + 2/(9*Fintype.card A) ≤
          (iid (uniformLaw V) 2).E (fun I => answers W X I (fun _ => a)))) ≤ δ := by
  rw [clause_density hk hz he]
  filter_upwards [Diagonal.separation W hk hz he
    (by linarith : density k z < density k z+ε) hc hq hd] with n hh
  intro V _ _ _ hv m hm
  refine (chance_mono _ ?_).trans (hh hv hm .distinct)
  exact fun X h hx => h ⟨hx.1,separated_word W X hx.2.1⟩

end Predicate

