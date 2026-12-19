module
public import ModuleSAT.Repair

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

theorem best_antitone (w : Marks G F k) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : x ≤ y) :
    best w t y ≤ best w t x := by
  obtain ⟨μ,he,hj,_⟩ := chosen w ht (hx.trans hy)
  have hh := best_support ht (hx.trans hy) ht hx he (Or.inl (add_le_add hy le_rfl))
  have hc : charge (x-y) (bill μ) ≤ 0 :=
    sum_nonpos fun U _ => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hy U)) (bill_nn μ U)
  rw [sub_self,zero_mul] at hh
  linarith

theorem discard_site (w : Marks G F k) (ht : 0 ≤ t) (μ : Law G) :
    t * (charge (inbox w μ) (bill μ) - gain w μ) ≤ best w t 0 := by
  let ν : Law G := point ⊥
  have hh := trial (w := w) ht (x := 0) le_rfl (μ := ν) (Or.inl (bottom_order _))
  have hb : bill ν = 0 := by
    funext C
    simp [ν,bill,cost]
  have hg := gain_support w (μ := μ) (ν := ν) (.inr (bottom_order μ))
  rw [charge_sub,hb,show charge (inbox w μ) 0 = 0 by simp [charge]] at hg
  rw [score,hb,show charge (inbox w ν) 0 = 0 by simp [charge]] at hh
  exact (mul_le_mul_of_nonneg_left (by linarith :
    charge (inbox w μ) (bill μ) - gain w μ ≤ 0 - gain w ν) ht).trans
    ((le_add_of_nonneg_left (Dist.nonneg _ hsize_nonneg)).trans hh)

def penalized (w : Marks G F k) (t : ℝ) (μ : Law G) :=
  score w t 0 μ - pinShare w t μ * log (Nat.card G)

theorem penalized_le (w : Marks G F k) (ht : 0 ≤ t) (μ : Law G) :
    penalized w t μ ≤ best w t 0 := by
  have hu : (update w t 0 μ).E hsize ≤ log (Nat.card G) := by
    rw [← hsize_top,← (update w t 0 μ).const (hsize ⊤)]
    exact Dist.mono _ fun _ => hsize_mono le_top
  unfold penalized
  rcases le_or_gt 1 (pinShare w t μ) with h|h
  · have hb := mul_le_mul_of_nonneg_right h (group_nn G)
    rw [score]
    linarith [discard_site w ht μ]
  let s := -log (1-pinShare w t μ)
  have hs : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr h).le
    (sub_le_self _ (share_nn w t μ)))
  have he : exp (-s) = 1 - pinShare w t μ := by
    rw [show -s = log (1-pinShare w t μ) by unfold s;ring,Real.exp_log (sub_pos.mpr h)]
  have hh := (trial ht (needle_nn _ hs) (Or.inr (repair_order w ht hs he))).trans
    (best_antitone w ht le_rfl (needle_nn _ hs))
  rw [score,pin_update w ht μ hs,hsize_bot,he] at hh
  rw [score]
  linarith [mul_le_mul_of_nonneg_left hu (share_nn w t μ)]

theorem penalized_fixed (h : update w t 0 μ = μ) :
    penalized w t μ = score w t 0 μ := by simp [penalized,pinShare,h]

/-- Unconstrained finite-dimensional formula. Maximizing over the whole simplex
    now gives exactly the same number as maximizing over exact fixed laws. -/
theorem penalty_exact (w : Marks G F k) (ht : 0 ≤ t) :
    IsGreatest (Set.range (penalized w t)) (best w t 0) := by
  obtain ⟨μ,he,hj,_⟩ := chosen w ht le_rfl
  exact ⟨⟨μ,(penalized_fixed he).trans hj⟩,by rintro _ ⟨ν,rfl⟩;exact penalized_le w ht ν⟩

end
end ModuleSAT

