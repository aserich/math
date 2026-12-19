module

public import Capacity.LimitCost

/-! A blind limiting reply is blind at every resolution. A perfect
limiting reply forces the row cost to tend to zero. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Layout ι} {Q : Ch P.Visible}

namespace Progressive
variable {A : P.Progressive Q} {S : Finset ι}

theorem Endpoint.below (h : A.Endpoint S) (n : ℕ) : A.y n ≤ mask S := by
  intro i b
  by_cases hi : i ∈ S
  · have he := (h i b).trans (ite_eq_left hi)
    exact (Resolution.blind (x:=A.answer i b) he n).trans (Ch.null_le _)
  rw [mask_full S hi]
  exact Ch.le_full _

theorem Endpoint.row_le (h : A.Endpoint S) (i : ι) :
    A.row i ≤ if i ∈ S then 1 else 0 := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    exact le_of_tendsto (A.row_lim i) (Eventually.of_forall fun _ ↦
      (Ch.residual_le fair _).trans_eq FD.ent_fair)
  have he (n : ℕ) : Row.cost (A.x n i) ≤ 32*(Row.out (A.x n i) false).residual fair := by
    linarith only [Row.row_upper (A.x n i),
      Row.input_le_reply (A.x n i) false false,Row.input_le_reply (A.x n i) true false]
  have hx := le_of_tendsto_of_tendsto' (A.row_lim i)
    ((A.res_lim i false).const_mul 32) he
  rw [h i false,ite_eq_right hi,mul_zero] at hx
  rwa [ite_eq_right hi]

theorem Endpoint.upper (h : A.Endpoint S) : A.cost ≤ P.H₀ + P.slack Q S := by
  have he : A.cost ≤ P.R Q (mask S) + ∑ i,(P.n i:ℝ)*A.row i := by
    refine le_of_tendsto_of_tendsto' A.value_lim (tendsto_const_nhds.add A.V_lim) ?_
    intro n
    exact (sub_le_self _ (P.U_nn _ _)).trans (add_le_add_left (P.R_mono Q (h.below n)) _)
  have hv : (∑ i,(P.n i:ℝ)*A.row i) ≤ ∑ i ∈ S,(P.n i:ℝ) := by
    refine (sum_le_sum (s:=univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (h.row_le i)
      (Nat.cast_nonneg (α:=ℝ) (P.n i)))).trans_eq ?_
    simp only [mul_ite,mul_one,mul_zero,← sum_filter]
    simp
  rw [mask_R] at he
  rw [slack]
  linarith only [he,hv]

theorem Endpoint.one (h : A.Endpoint S) (i : ι) (hi : i ∈ S) : A.post i false = 1 := by
  refine tendsto_nhds_unique (A.h_lim i) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n ↦ ?_))
  have he : A.y n i false ≤ Ch.null B₂ :=
    (h.below n i false).trans (mask_blind S hi _)
  have hz : (A.y n i false).Z = 1 := le_antisymm (Ch.Z_range _).2
    (Ch.Z_null.symm.trans_le (Ch.Z_anti he))
  apply Eq.symm
  apply Ch.residual_one
  apply Ch.blind
  rw [P.punct_Z,hz,one_pow]

theorem Endpoint.zero (h : A.Endpoint S) (i : ι) (hi : i ∉ S) : A.post i false = 0 := by
  refine le_antisymm ?_ (A.post_range i false).1
  refine le_trans (b:=A.res i false) ?_ ((h i false).trans (ite_eq_right hi)).le
  apply le_ciInf
  intro n
  exact (Resolution.stage _ n).trans (Ch.residual_anti _ (Ch.right (A.x n i false)
    (A.y n i false)))

theorem Endpoint.lower (h : A.Endpoint S) : P.H₀ + P.slack Q S ≤ A.cost := by
  have he := A.subset S
  have hh (i : ι) :
      (if i ∈ S then (P.n i:ℝ)-P.k i else (P.n i:ℝ)*A.post i true) ≤
      P.n i*A.corr i-P.k i*A.post i false := by
    have hg := A.excess_nn i
    unfold excess at hg
    by_cases hi : i ∈ S
    · rw [h.one i hi] at hg ⊢
      rw [ite_eq_left hi]
      linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ A.corr i by linarith only [hg])
        (Nat.cast_nonneg (α:=ℝ) (P.n i))]
    rw [h.zero i hi] at hg ⊢
    rw [ite_eq_right hi]
    linarith only [mul_le_mul_of_nonneg_left
      (show A.post i true ≤ A.corr i by linarith only [hg])
      (Nat.cast_nonneg (α:=ℝ) (P.n i))]
  have hl := he.trans (sum_le_sum fun i _ ↦ hh i)
  rw [cost]
  linarith only [hl]

theorem Endpoint.value (h : A.Endpoint S) : A.cost = P.H₀ + P.slack Q S :=
  le_antisymm h.upper h.lower

end Progressive
end Layout
end
end Capacity

