module

public import Capacity.Converse
public import Capacity.Achieve

/-! Move an arbitrary point of the closed Shannon region to strict cuts,
keeping its active coordinates and a common bound on punctured degree. -/
@[expose] public section
namespace Capacity
open Filter Finset
noncomputable section

namespace MAC

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {X : ι → Type} [∀ i,Fintype (X i)] {F : Class X} {R : ι → ℝ}

structure Below (R V : ι → ℝ) (ε : ℝ) : Prop where
  nn : ∀ i,0 ≤ V i
  le : ∀ i,V i ≤ R i
  low : ∀ i,R i-ε ≤ V i
  floor : ∀ i,positive R i ≤ 2*positive V i
  high : ∀ i,positive V i ≤ positive R i

theorem shrink (h : Shannon F R) {ε : ℝ} (he : 0 < ε) :
    ∃ V : ι → ℝ, Below R V ε ∧ ∃ (D : Design X) (ρ : ℝ),0 < ρ ∧
      ∀ W,F W → D.Interior W V ρ := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (positive R) univ_nonempty
  let δ := min (ε/2) (positive R j/4)
  have hd : 0 < δ := lt_min (by positivity) (div_pos (positive_pos R j) (by norm_num))
  have hd1 : 2*δ ≤ ε := by linarith only [show δ ≤ ε/2 from min_le_left _ _]
  have hd2 (i : ι) : 4*δ ≤ positive R i := by
    linarith only [hj i (mem_univ i),show δ ≤ positive R j/4 from min_le_right _ _]
  let V := fun i ↦ if 0 < R i then R i-2*δ else 0
  have ha (i : ι) (hi : 0 < R i) : 0 < V i ∧ 4*δ ≤ R i := by
    have hu := hd2 i
    simp only [positive,hi,ite_true] at hu
    simp only [V,hi,ite_true]
    exact ⟨by linarith,hu⟩
  have hx (i : ι) : V i ≤ R i := by
    unfold V
    split
    · linarith
    exact h.1 i
  have hn : Below R V ε := by
    refine ⟨?_,hx,?_,?_,?_⟩
    · intro i
      by_cases hi : 0 < R i
      · exact (ha i hi).1.le
      simp [V,hi]
    · intro i
      unfold V
      split <;> linarith
    · intro i
      by_cases hi : 0 < R i
      · simp only [positive,hi,(ha i hi).1,ite_true]
        simp only [V,hi,ite_true]
        linarith only [(ha i hi).2]
      simp [positive,V,hi]
    intro i
    by_cases hi : 0 < R i
    · simp only [positive,(ha i hi).1,hi,ite_true]
      exact hx i
    simp [positive,V,hi]
  obtain ⟨D,hD⟩ := h.2 δ hd
  refine ⟨V,hn,D,δ,hd,fun W hW S hs hS ↦ ?_⟩
  have hsub (i : ι) (hi : i ∈ S) : V i+2*δ ≤ R i := by
    have hp : 0 < R i := lt_of_lt_of_le (mem_filter.mp (hS hi)).2 (hx i)
    simp [V,hp]
  have ht := sum_le_sum hsub
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ht
  have hc : (1:ℝ) ≤ S.card := by
    exact_mod_cast one_le_card.mpr (nonempty_iff_ne_empty.mpr hs)
  have hu := hD W hW S
  unfold total at hu ⊢
  linarith only [ht,hu,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*δ)]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem Below.degree {V : ι → ℝ} {ε : ℝ} (h : Below R V ε)
    {d : ℕ} (hg : Degree X (positive R) d) : Degree X (positive V) (2*d) := by
  intro i
  push_cast
  exact (hg i).trans ((mul_le_mul_of_nonneg_left (h.floor i)
    (Nat.cast_nonneg (α:=ℝ) d)).trans_eq (by ring))

end MAC
end
end Capacity

