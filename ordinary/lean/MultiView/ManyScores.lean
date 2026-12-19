module

public import MultiView.ManyPartitions

@[expose] public section

/-! Piecewise-linear scores and the price of separating a true object. -/

namespace MultiView.Many
open Finset
noncomputable section

def piece (s A t : ℝ) := t*s - t^2*A/2

def fwd {k : ℕ} (p : Fin (k+1)) : ℝ :=
  if 2 ≤ p.val then ((p.val:ℝ)-1)/p.val else 0

def rev {k : ℕ} (p : Fin (k+1)) : ℝ :=
  if 2 ≤ p.val then -1/(p.val:ℝ) else 0

def score (k : ℕ) (A s : ℝ) :=
  univ.sup' univ_nonempty (fun p : Fin (k+1) => piece s A (fwd p))

def down (k : ℕ) (A s : ℝ) :=
  univ.sup' univ_nonempty (fun p : Fin (k+1) => piece (s-A) A (rev p))

theorem fwd_le {k : ℕ} (p : Fin (k+1)) : |fwd p| ≤ 1 := by
  unfold fwd
  split
  · next h =>
    have hp : 2 ≤ (p.val:ℝ) := by exact_mod_cast h
    rw [abs_le]
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
      (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
  · simp

theorem rev_le {k : ℕ} (p : Fin (k+1)) : |rev p| ≤ 1 := by
  unfold rev
  split
  · next h =>
    have hp : 2 ≤ (p.val:ℝ) := by exact_mod_cast h
    rw [abs_le]
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
      (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
  · simp

theorem score_nonneg (k : ℕ) (A s : ℝ) : 0 ≤ score k A s := by
  rw [score, le_sup'_iff]
  exact ⟨0, mem_univ _, by simp [piece, fwd]⟩

theorem down_nonneg (k : ℕ) (A s : ℝ) : 0 ≤ down k A s := by
  rw [down, le_sup'_iff]
  exact ⟨0, mem_univ _, by simp [piece, rev]⟩

theorem separate {k p : ℕ} (hp : 2 ≤ p) (hk : p ≤ k) (A s : ℝ) :
    (((p:ℝ)-1)/(2*p))*A ≤ score k A s + ((p:ℝ)-1)*down k A s := by
  let q : Fin (k+1) := ⟨p,Nat.lt_succ_of_le hk⟩
  have hn : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  calc
    _ = piece s A (fwd q) + ((p:ℝ)-1)*piece (s-A) A (rev q) := by
      simp only [q,fwd,rev,hp,ite_true,piece]
      field_simp
      ring
    _ ≤ _ := by
      exact add_le_add (le_sup' (s := univ) (f := fun t : Fin (k+1) => piece s A (fwd t))
        (mem_univ q)) (mul_le_mul_of_nonneg_left
          (le_sup' (s := univ) (f := fun t : Fin (k+1) => piece (s-A) A (rev t))
            (mem_univ q)) (by linarith))

variable {V : Type*} [Fintype V] [LinearOrder V]

def Signal (A : Edge V → ℝ) (L δ : ℝ) : Prop :=
  ∀ B : Finset V, B.Nonempty → B ≠ univ → 4*(L+δ) ≤ boundary A B

/-- Total transformed true weight lost when a partition breaks up a match. -/
def Loss (W : Edge V → ℝ) (c δ : ℝ) : Prop :=
  ∀ P : Part V, Split P → (univ : Finset V) ∉ P →
    ((P.card:ℝ)-1)*(c+δ) ≤ (∑ p, W p) - ∑ B ∈ P, inside W B


/-- Sum one score inequality over each cut and use double counting. -/
theorem loss_of_signal (a : V) {A : Edge V → ℝ} {L δ : ℝ} (hs : Signal A L δ)
    (s : Edge V → ℝ) :
    Loss (fun p => score (Fintype.card V) (A p) (s p))
      (L - ∑ p, down (Fintype.card V) (A p) (s p)) δ := by
  intro P hP hu
  let W := fun p => score (Fintype.card V) (A p) (s p)
  let Q := fun p => down (Fintype.card V) (A p) (s p)
  let m : ℝ := P.card
  have hp := hP.at_least_two a hu
  have hm : 2 ≤ m := by unfold m; exact_mod_cast hp
  let t := (m-1)/(2*m)
  have hb (B : Finset V) (h : B ∈ P) :
      t*(4*(L+δ)) ≤ boundary W B + (m-1)*boundary Q B := by
    refine (mul_le_mul_of_nonneg_left (hs B (hP.inhabited B h)
      (fun e => hu (e ▸ h))) (by unfold t; exact div_nonneg (by linarith) (by linarith))).trans ?_
    unfold boundary
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p _
    split
    · exact separate hp hP.size _ _
    · simp
  have h := sum_le_sum hb
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, hP.twice, hP.twice] at h
  have hn : 0 ≤ ∑ B ∈ P, inside Q B := by
    apply sum_nonneg
    intro B _
    exact sum_nonneg fun p _ => by split <;> first | exact down_nonneg _ _ _ | exact le_rfl
  have he : (P.card:ℝ) * (t*(4*(L+δ))) = 2*(m-1)*(L+δ) := by
    change m * _ = _
    have hmp : 0 < m := by linarith
    unfold t
    field_simp
    ring
  rw [he] at h
  change (m-1)*(L - ∑ p, Q p + δ) ≤ (∑ p, W p) - ∑ B ∈ P, inside W B
  linarith only [h, mul_nonneg (show 0 ≤ m-1 by linarith) hn]

end
end MultiView.Many
