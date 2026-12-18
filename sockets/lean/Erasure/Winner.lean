module
public import Erasure.Stationary

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {ε u v z : ℝ}

theorem have_winner (ε : ℝ) :
    ∃ x ∈ Probability, IsMaxOn (value ε) Probability x :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (fun x _ => (val_deriv ε x).continuousAt.continuousWithinAt)

def best (ε : ℝ) := (have_winner ε).choose

def maximum (ε : ℝ) := value ε (best ε)

theorem best_mem (ε : ℝ) : best ε ∈ Probability := (have_winner ε).choose_spec.1
theorem best_max (ε : ℝ) : IsMaxOn (value ε) Probability (best ε) := (have_winner ε).choose_spec.2

theorem always_nonneg (ε : ℝ) : 0 ≤ maximum ε :=
  (zero_value ε).symm.trans_le (best_max ε (Set.left_mem_Icc.mpr zero_le_one))

theorem below (he : ε ∈ Probability) (hl : ε ≤ threshold) : maximum ε = 0 := by
  rcases (best_mem ε).1.eq_or_lt with h|h
  · rw [maximum,← h,zero_value]
  obtain ⟨hl',hu⟩ := maximum_branch he (best_mem ε) (best_max ε) h
  have hh : best ε ∈ Set.Icc (0.43:ℝ) 1 :=
    ⟨tie_high.1.trans hl',(best_mem ε).2⟩
  have ht := le_antisymm hl ((rate_up.monotoneOn tie_high hh hl').trans_eq hu)
  have heq := rate_up.injOn hh tie_high (hu.trans ht)
  rw [maximum,heq,linear_value,ht,sub_self,zero_mul]

theorem above (hl : threshold < ε) : 0 < maximum ε := by
  apply lt_of_lt_of_le _ (best_max ε tie_mem)
  rw [linear_value]
  exact mul_pos (sub_pos.mpr hl)
    (pow_pos (response_pos (by linarith [tie_high.1]) tie_mem.2) 3)

theorem high_best (he : ε ∈ Probability) (hl : threshold < ε) :
    best ε ∈ Set.Icc (0.43:ℝ) 1 ∧ tie < best ε ∧ rate (best ε) = ε := by
  have hp : 0 < best ε := lt_of_le_of_ne (best_mem ε).1 (fun h => by
    have := above hl
    rw [maximum,← h,zero_value] at this
    exact (lt_irrefl _ this))
  obtain ⟨hh,ht⟩ := maximum_branch he (best_mem ε) (best_max ε) hp
  have ht' : best ε ∈ Set.Icc (0.43:ℝ) 1 := ⟨tie_high.1.trans hh,(best_mem ε).2⟩
  exact ⟨ht',(rate_up.lt_iff_lt tie_high ht').mp (by rwa [ht]),ht⟩

theorem largest_root (he : ε ∈ Probability) (hl : threshold < ε) :
    IsGreatest {x ∈ Probability | x = ε*response x^2} (best ε) := by
  have hh := high_best he hl
  refine ⟨⟨best_mem ε,stationary he (best_mem ε) (best_max ε)⟩,?_⟩
  rintro x ⟨hx,h⟩
  by_contra! h'
  have hu : x ∈ Set.Icc (0.43:ℝ) 1 := ⟨hh.1.1.trans h'.le,hx.2⟩
  have hz : rate x = ε :=
    (div_eq_iff (pow_ne_zero 2 (response_pos (by linarith [hu.1]) hx.2).ne')).mpr h
  have := rate_up hh.1 hu h'
  rw [hh.2.2,hz] at this
  exact lt_irrefl _ this


end
end OnePool.Erasure
