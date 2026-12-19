module
public import ModuleSAT.Messages

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

theorem Below.size (h : Below μ ν) : μ.E hsize ≤ ν.E hsize :=
  h _ fun _ _ he => hsize_mono he

theorem Below.atom (h : Below μ ν) (C : AddSubgroup G) :
    log 2 * (μ C - ν C) ≤ ν.E hsize - μ.E hsize := by
  have he := h (fun U => hsize U + log 2 * mask (U=C)) (by
    intro S T hst
    rcases hst.eq_or_lt with rfl|hl
    · exact le_rfl
    have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    linarith [hsize_gap hl,mul_le_of_le_one_right hp.le (mask_le (S=C)),
      mul_nonneg hp.le (mask_nn (T=C))])
  simp only [Dist.add,Dist.left,Dist.test] at he
  linarith

theorem Below.rigid (h : Below μ ν) (he : ν.E hsize ≤ μ.E hsize) : μ = ν := by
  have hl (C : AddSubgroup G) : μ C ≤ ν C := by
    have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
      ((h.atom C).trans (sub_nonpos.mpr he)) hp)
  apply Dist.ext
  intro C
  by_contra hn
  have hs := sum_lt_sum (s := univ) (fun i _ => hl i)
    ⟨C,mem_univ _,(hl C).lt_of_ne hn⟩
  rw [μ.one,ν.one] at hs
  exact lt_irrefl _ hs

theorem bill_diff (h : Below μ ν) (h' : C ≤ T) :
    (bill ν - bill μ) T ≤ (bill ν - bill μ) C := by
  have he := h.anti (f := fun S => cost S T - cost S C)
    (fun _ _ hst => cost_submodular hst h')
  simp only [Dist.sub] at he
  simp only [bill,Pi.sub_apply]
  linarith

theorem change_cost (μ ν : Law G) (a : Mark G F k) (U : Config (AddSubgroup G) k) (i : Fin k) :
    changeOne μ ν (fun u => hsize (reach a u)) i U = (bill ν - bill μ) (msg a U i) := by
  simp only [changeOne,reach_update,Dist.add,Dist.const,add_sub_add_left_eq_sub]
  rfl

theorem gain_est (w : Marks G F k) (h : ∀ C, bill ν C - bill μ C ≤ ε) :
    gain w ν - gain w μ ≤ k * ε := by
  unfold gain
  rw [← Dist.sub]
  refine (w.mono fun a => weave_est μ ν (fun u => hsize (reach a u)) (fun _ => ε)
    (fun i _ _ => weave_le _ _ _ (fun u => ?_))).trans ?_
  · rw [change_cost]
    exact h _
  simp

/-- Diminishing returns along ordered laws. -/
theorem gain_support (w : Marks G F k) (h : Below μ ν ∨ Below ν μ) :
    gain w ν - gain w μ ≤ charge (inbox w μ) (bill ν - bill μ) := by
  rw [inbox_charge,gain,gain,← w.sub]
  apply w.mono
  intro a
  rw [Dist.sum]
  apply weave_est
  intro i S _
  simp only [funext (fun u => change_cost μ ν a u i)]
  rcases h with h|h
  · have hh := h.weave (f := fun u => 0 - (bill ν - bill μ) (msg a u i))
      (fun _ _ hle => sub_le_sub le_rfl (bill_diff h (msg_mono a hle i))) S
    simp only [weave,Dist.sub,Dist.const,sub_le_sub_iff_left] at hh
    exact hh
  · apply h.reverse
    intro u v huv
    have he := bill_diff h (msg_mono a huv i)
    simp only [Pi.sub_apply] at he ⊢
    linarith

/-- The diagonal incidence correction k g - ∑ g_{-j}. -/
theorem inbox_bill (w : Marks G F k) (μ : Law G) :
    charge (inbox w μ) (bill μ) =
      w.E fun a => (iid μ k).E fun U => ∑ i, (hsize (reach a U) - hsize (omitAt a U i)) := by
  rw [inbox_charge]
  apply Dist.eq
  intro a
  rw [Dist.sum,Dist.sum]
  apply sum_congr rfl
  intro i _
  symm
  rw [iid_refresh μ i]
  apply Dist.eq
  intro u
  simp only [reach_cost]
  simp only [msg,omitAt,Function.update_idem,Function.update_self]
  rfl

end
end ModuleSAT

