module

public import MultiView.Assignment

@[expose] public section

/-!
End-to-end deterministic theorem for three lists. In this file A,B,D
are the energies of pairs 12, 13, 23. The inputs S are raw score tables.
L is the budget per object, δ is the slack. No information about which
plan wins is assumed.
-/

namespace MultiView.Three
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def transformed (S : Tables I) (A B D : ℝ) : Tables I where
  ab := fun i j => score A (S.ab i j)
  ac := fun i j => score B (S.ac i j)
  bc := fun i j => score D (S.bc i j)

/-- Proof-only downward fluctuation at one true object. -/
def fluctuation (S : Tables I) (A B D : ℝ) (i : I) : ℝ :=
  down A (S.ab i i) + down B (S.ac i i) + down D (S.bc i i)

/-- Sum over a bounded object set, with each distinct false pair used once. -/
def evidence (S : Tables I) (A B D : ℝ) (U : Finset I) : ℝ :=
  (∑ p, if ends p ⊆ U then falseWeight (transformed S A B D) p else 0) +
    ∑ i ∈ U, fluctuation S A B D i

/-- The deterministic good event used by the probabilistic argument. -/
def Good (S : Tables I) (A B D L : ℝ) (M : ℕ) : Prop :=
  ∀ U : Finset I, U.card ≤ M → evidence S A B D U ≤ (U.card : ℝ)*L

omit [Fintype I] in
theorem transformed_nonneg (S : Tables I) (A B D : ℝ) (p : Item I) :
    0 ≤ falseWeight (transformed S A B D) p := by
  unfold falseWeight
  split
  · exact le_rfl
  · split <;> exact score_nonneg _ _

theorem Good.budget {S : Tables I} {A B D L : ℝ} {M : ℕ}
    (h : Good S A B D L M) :
    LocalBudget ends (falseWeight (transformed S A B D))
      (fun i => L - fluctuation S A B D i) M := by
  intro U hU
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  exact le_sub_iff_add_le.mpr (h U hU)

theorem Good.nonneg {S : Tables I} {A B D L : ℝ} {M : ℕ}
    (h : Good S A B D L M) (hM : 1 ≤ M) (i : I) :
    0 ≤ L - fluctuation S A B D i := by
  have h1 := h.budget {i} (by simpa)
  rw [sum_singleton] at h1
  refine le_trans (sum_nonneg fun p _ => ?_) h1
  split
  · exact transformed_nonneg _ _ _ _ _
  · exact le_rfl

/-- No integrality restriction. The ordinary LP has the relabeled identity
as its unique optimizer. -/
def Recovers (W : Tables I) : Prop :=
  Feasible (identityPlan (I := I)) ∧
    ∀ z, Feasible z → z ≠ identityPlan → objective W z < objective W identityPlan

/-- Deterministic three-view recovery from the local event and the three cuts. -/
theorem recover {S : Tables I} {A B D L δ : ℝ} {M r : ℕ}
    (hd : 0 ≤ δ) (hM : 3^r ≤ M) (hmargin : L < (r : ℝ)*δ)
    (hAB : 4*(L+δ) ≤ A+B) (hAD : 4*(L+δ) ≤ A+D) (hBD : 4*(L+δ) ≤ B+D)
    (h : Good S A B D L M) :
    Recovers (transformed S A B D) := by
  let c := fun i => L - fluctuation S A B D i
  have hn : 1 ≤ M := le_trans (Nat.one_le_pow r 3 (by decide)) hM
  have hupper : ∀ i, c i ≤ L := by
    intro i
    refine sub_le_self _ (add_nonneg (add_nonneg (down_nonneg _ _) (down_nonneg _ _))
      (down_nonneg _ _))
  refine ⟨identity_feasible, fun z hz hne =>
    unique_assignment _ c hd (h.nonneg hn) hupper (transformed_nonneg S A B D)
      h.budget hM hmargin (fun i => ?_) hz hne⟩
  exact cut_losses A B D (S.ab i i) (S.ac i i) (S.bc i i) L δ hAB hAD hBD

/-- The constants of the research draft. Set ℓ = log n and r = ⌈16 / ε⌉.
    This is an implication on fixed tables. The proof of a distributional
    bound for the event Good is a separate question. -/
theorem recover_at_margin {S : Tables I} {A B D ε ℓ : ℝ} {r : ℕ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hn : 0 < ℓ) (hr : 16 ≤ (r : ℝ)*ε)
    (hAB : (4+3*ε/2)*ℓ ≤ A+B) (hAD : (4+3*ε/2)*ℓ ≤ A+D)
    (hBD : (4+3*ε/2)*ℓ ≤ B+D)
    (h : Good S A B D ((1+ε/8)*ℓ) (3^(r+1))) :
    Recovers (transformed S A B D) := by
  have key : (1+ε/8)*ℓ < (r : ℝ)*(ε/4*ℓ) := by
    have ha := mul_le_mul_of_nonneg_right he1 hn.le
    have hb := mul_le_mul_of_nonneg_right hr hn.le
    linarith only [ha, hb, hn]
  exact recover (δ := ε/4*ℓ) (by positivity)
    (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ r)) key
    (by linarith) (by linarith) (by linarith) h

end
end MultiView.Three
