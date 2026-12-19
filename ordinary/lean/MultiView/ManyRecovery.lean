module

public import MultiView.ManyAssignment

@[expose] public section

/-! Recovery if all bounded sets of objects satisfy the evidence bound. -/

namespace MultiView.Many
open Finset
noncomputable section

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

def transformed (S : Tables V I) (A : Edge V → ℝ) : Tables V I :=
  fun p => score (Fintype.card V) (A p.1) (S p)

def fluctuation (S : Tables V I) (A : Edge V → ℝ) (i : I) : ℝ :=
  ∑ p, down (Fintype.card V) (A p) (S (p,i,i))

def evidence (S : Tables V I) (A : Edge V → ℝ) (U : Finset I) : ℝ :=
  (∑ p, if ends p ⊆ U then falseWeight (transformed S A) p else 0) + ∑ i ∈ U, fluctuation S A i

def Good (S : Tables V I) (A : Edge V → ℝ) (L : ℝ) (M : ℕ) : Prop :=
  ∀ U : Finset I, U.card ≤ M → evidence S A U ≤ (U.card:ℝ)*L

variable {S : Tables V I} {A : Edge V → ℝ} {L : ℝ} {M : ℕ}

omit [Fintype I] in
theorem nonneg (S : Tables V I) (A : Edge V → ℝ) (p : Item V I) :
    0 ≤ falseWeight (transformed S A) p := by
  unfold falseWeight
  split
  · exact le_rfl
  · exact score_nonneg _ _ _

theorem Good.budget (h : Good S A L M) :
    LocalBudget ends (falseWeight (transformed S A)) (fun i => L - fluctuation S A i) M := by
  intro U hU
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  exact le_sub_iff_add_le.mpr (h U hU)

theorem Good.nonneg (h : Good S A L M) (hM : 1 ≤ M) (i : I) : 0 ≤ L - fluctuation S A i := by
  have h1 := h.budget {i} (by simpa)
  rw [sum_singleton] at h1
  refine le_trans (sum_nonneg fun p _ => ?_) h1
  split
  · exact Many.nonneg _ _ _
  · exact le_rfl

/-- Deterministic theorem for any fixed number of views. Each candidate
tuple is constrained by its own local partition distribution. -/
theorem recover (a : V) {ε ℓ η : ℝ} {r : ℕ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hn : 0 < ℓ) (hr : 16 ≤ (r:ℝ)*ε)
    (hs : Signal A ((1+ε/8)*ℓ) (ε/4*ℓ))
    (h : Good S A ((1+ε/8)*ℓ) ((Fintype.card V+1)^r)) (ht : η ≤ ε/16*ℓ) :
    Stable a (transformed S A) η := by
  let L := (1+ε/8)*ℓ
  let δ := ε/4*ℓ
  let c := fun i => L - fluctuation S A i
  have hupper (i : I) : c i ≤ L := sub_le_self _ (sum_nonneg fun _ _ => down_nonneg _ _ _)
  have hb : L < (r:ℝ) * (δ-2*η) := by
    unfold L δ
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_right hr hn.le, mul_le_mul_of_nonneg_right he1 hn.le, hn]
  exact stable a _ c (δ := δ) (by unfold δ; positivity)
    (h.nonneg (Nat.one_le_pow _ _ (by omega))) hupper (nonneg S A) h.budget le_rfl
    (fun i => loss_of_signal a hs (known S i)) hb

end
end MultiView.Many
