module
public import Diagonal.Equality

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section

namespace Statement
open scoped Classical
variable {A M : Type} [Fintype A] [Fintype M] [DecidableEq A] [Nonempty A] {k n m : ℕ}

/-- Average agreement at two independent uniform locations under a uniform solution. -/
def diagonalFrequency (D : Finset (Fin n → A)) :=
  (∑ I : Fin 2 → Fin n, ((D.filter (fun z => z (I 0) = z (I 1))).card:ℝ) / D.card) /
    (n:ℝ)^2

theorem frequency [NeZero n] {W : Rules A M k} {X : Sample (Fin n) M m k}
    (hp : 0 < found W X) :
    diagonalFrequency (pool W X) = equalityRate W X := by
  have he (I : Config (Fin n) 2) :
      chance (answers W X I) (fun v => v 0 = v 1) =
      (((pool W X).filter (fun z => z (I 0) = z (I 1))).card:ℝ) / (pool W X).card := by
    have hh := solution_sum W X (fun z => mask (z (I 0) = z (I 1)))
    simp_rw [← mask_and] at hh
    rw [pool_size] at hh hp
    rw [eq_div_iff hp.ne',mul_comm]
    simp only [chance,answers,Dist.image_E,Function.comp_apply]
    rw [hh,pool,filter_filter]
    simp only [mask_def,sum_boole]
  rw [equalityRate,iid_uniform,uniformLaw,Dist.uniform_E]
  simp only [he,Config,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rfl

/-- Uniform fixed margins. Both statements concern sampling with replacement,
    including in the model with distinct entries within each constraint. -/
theorem two_ninths (hk : 3 ≤ k) (weight : M → ℝ) (hn : ∀ i, 0 ≤ weight i)
    (hs : ∑ i, weight i = 1) (R : M → (Fin k → A) → Prop)
    (hu : ∀ i j x, ∃! a, R i (Function.update x j a))
    (hc : ∃ c : A, ∀ i, 0 < weight i → R i (fun _ => c)) (hq : 2 ≤ Fintype.card A)
    {z a δ : ℝ} (hz : 0 < z) (he : z*(exp z-1)/(exp z-1-z) = k)
    (ha : g k z < a) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a*n ≤ (m:ℝ) → ∀ d,
      probability weight R d n m
        (fun D => ¬(D.Nonempty ∧ (Fintype.card A:ℝ)⁻¹ + 2/9 ≤ diagonalFrequency D ∧
          2/9 ≤ averageTV D 2)) ≤ δ := by
  let W : Rules A M k := ⟨⟨weight,hn,hs⟩,R,hu⟩
  filter_upwards [UE.Diagonal.separation W hk hz he ha hc hq hδ,eventually_ge_atTop k] with n hh hn'
  have : NeZero n := ⟨by omega⟩
  intro m hm d
  change probability W.law W.test d n m _ ≤ δ
  rw [← read_event,finite_event _ _ hn']
  refine le_trans (chance_mono _ ?_) (hh (Fintype.card_fin n) hm (style d))
  intro X hx h
  obtain ⟨hp,heq,hl⟩ := h
  rw [← frequency hp] at heq
  rw [finite_error hp,distanceToFlat,Fintype.card_fin] at hl
  rw [pool_size,Nat.cast_pos,card_pos] at hp
  exact hx ⟨hp,heq,hl⟩

end Statement
end
end UE
