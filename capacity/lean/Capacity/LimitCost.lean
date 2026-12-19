module

public import Capacity.Progressive

/-! The limiting cost is the limit of ordinary two-field potentials,
and the exact cut lower bound retains the row excesses. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Layout ι} {Q : Ch P.Visible}

namespace Progressive
variable (A : P.Progressive Q)

theorem missing_lim : Tendsto (fun n ↦ P.G Q (A.y n)) atTop (𝓝 A.missing) := by
  apply tendsto_atTop_ciInf
  · intro j k h
    exact Ch.residual_anti P.prior (Ch.held_mono Q P.read
      (x:=P.feedV (A.y j)) (x':=P.feedV (A.y k)) (fun l ↦ A.incY h l.1.1 true))
  exact ⟨0,by rintro _ ⟨n,rfl⟩;exact Ch.residual_nonneg _ _⟩

theorem V_lim : Tendsto (fun n ↦ P.V (A.x n)) atTop (𝓝 (∑ i,(P.n i:ℝ)*A.row i)) :=
  tendsto_finsetSum univ fun i _ ↦ (A.row_lim i).const_mul _

theorem U_lim : Tendsto (fun n ↦ P.U (A.y n) (A.x n)) atTop
    (𝓝 (∑ i,16*(P.n i:ℝ)*∑ b,A.gain i b)) :=
  tendsto_finsetSum univ fun i _ ↦ (tendsto_finsetSum univ fun b _ ↦
    A.gain_lim i b).const_mul _

theorem h_lim (i : ι) :
    Tendsto (fun n ↦ P.h (A.y n) i) atTop (𝓝 (A.post i false)) := A.site_lim i false
theorem v_lim (i : ι) :
    Tendsto (fun n ↦ P.v Q (A.y n) i) atTop (𝓝 (A.post i true)) := A.site_lim i true

theorem R_lim : Tendsto (fun n ↦ P.R Q (A.y n)) atTop
    (𝓝 (P.H₀-A.missing-∑ i,(P.k i:ℝ)*A.post i false)) := by
  simp_rw [site_identity]
  exact (A.missing_lim.const_sub P.H₀).sub
    (tendsto_finsetSum univ fun i _ ↦ (A.h_lim i).const_mul _)

theorem value_lim :
    Tendsto (fun n ↦ P.R Q (A.y n) + P.V (A.x n) - P.U (A.y n) (A.x n))
      atTop (𝓝 A.cost) := by
  have he := (A.R_lim.add A.V_lim).sub A.U_lim
  have hu : A.cost = P.H₀-A.missing-(∑ i,(P.k i:ℝ)*A.post i false)+
      (∑ i,(P.n i:ℝ)*A.row i)-(∑ i,16*(P.n i:ℝ)*∑ b,A.gain i b) := by
    have hh (i : ι) : (P.n i:ℝ)*A.corr i = P.n i*A.row i-16*P.n i*∑ b,A.gain i b := by
      rw [corr,← mul_sum]
      ring
    simp only [cost,hh,sum_sub_distrib]
    ring
  rw [hu]
  exact he

theorem subset (S : Finset ι) : A.missing+P.slack Q S ≤
    ∑ i, if i ∈ S then (P.n i:ℝ) - P.k i else (P.n i:ℝ)*A.post i true := by
  have hu : Tendsto (fun n ↦ ∑ i,if i ∈ S then (P.n i:ℝ) - P.k i else
      (P.n i:ℝ)*P.v Q (A.y n) i) atTop
      (𝓝 (∑ i,if i ∈ S then (P.n i:ℝ) - P.k i else (P.n i:ℝ)*A.post i true)) := by
    refine tendsto_finsetSum univ ?_
    intro i _
    by_cases h : i ∈ S
    · simp only [ite_eq_left h];exact tendsto_const_nhds
    simp only [ite_eq_right h]
    exact (A.v_lim i).const_mul _
  exact le_of_tendsto_of_tendsto' (A.missing_lim.add_const _) hu
    (fun n ↦ P.subset Q (A.y n) S)

theorem lower (S₀ : Finset ι) (hmin : ∀ S,P.slack Q S₀ ≤ P.slack Q S) :
    P.H₀+P.slack Q S₀ + ∑ i,(P.n i:ℝ)*A.excess i ≤ A.cost := by
  have hb (S : Finset ι) (_ : S ⊆ univ) :
      A.missing+P.slack Q S₀ + (if S = ∅ then 0 else (0:ℝ)) ≤
      ∑ i, if i ∈ S then (P.n i:ℝ)-P.k i else (P.n i:ℝ)*A.post i true := by
    rw [ite_self,add_zero]
    exact (add_le_add_right (hmin S) _).trans (A.subset S)
  have he := subset_average univ _ _ (fun i ↦ A.post i false)
    (fun i ↦ A.post_range i false) _ _ hb
  rw [zero_mul,add_zero] at he
  have hh (i : ι) : (1-A.post i false)*((P.n i:ℝ)*A.post i true)+
      A.post i false*((P.n i:ℝ)-P.k i) =
      (P.n i*A.corr i-P.k i*A.post i false)-P.n i*A.excess i := by
    unfold excess
    ring
  simp only [hh,sum_sub_distrib] at he
  rw [cost,sum_sub_distrib]
  linarith only [he]

def Endpoint (S : Finset ι) :=
  ∀ i b,A.res i b = if i ∈ S then 1 else 0

theorem endpoint (S₀ : Finset ι) (hmin : ∀ S,P.slack Q S₀ ≤ P.slack Q S)
    (he : A.cost = P.H₀+P.slack Q S₀) : ∃ S,A.Endpoint S := by
  have hz (i : ι) : A.excess i = 0 := by
    have h := single_le_sum (f:=fun i ↦ (P.n i:ℝ)*A.excess i)
      (fun j _ ↦ mul_nonneg (by positivity) (A.excess_nn j)) (mem_univ i)
    refine le_antisymm ?_ (A.excess_nn i)
    exact nonpos_of_mul_nonpos_right (show (P.n i:ℝ)*A.excess i ≤ 0 by
      linarith only [h,he,A.lower S₀ hmin]) (Nat.cast_pos.mpr (P.n_pos i))
  refine ⟨univ.filter (fun i ↦ ∀ q,A.res i q = 1),fun i b ↦ ?_⟩
  simp only [mem_filter,mem_univ,true_and]
  split
  · exact ‹∀ q,A.res i q = 1› b
  rename_i h
  obtain ⟨q,hq⟩ := not_forall.mp h
  have hp := sub_pos.mpr (lt_of_le_of_ne (Resolution.range (A.answer i q)).2 hq)
  have h0 := A.stable i q b
  rw [hz i,mul_zero] at h0
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hp) (sq_nonneg _))

end Progressive
end Layout
end
end Capacity

