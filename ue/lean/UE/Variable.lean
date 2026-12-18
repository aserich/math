module
public import UE.Code

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A]

theorem mixExcess (c : I → A → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : 1 ≤ ∑ i, w i) (hc : ∀ i, Code (c i)) :
    Code (fun a => ∑ i, w i * c i a) := by
  let z := ∑ i, w i
  have hp : 0 < z := lt_of_lt_of_le zero_lt_one hs
  have hh : ∑ i, w i / z = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hp.ne'
  apply (mix c (fun i => w i / z) (fun i => div_nonneg (hw i) hp.le) hh hc).mono
  intro a
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (div_le_self (hw i) hs) ((hc i).nonneg a)

def pad (b l : ℝ) := max (b-l) 0

theorem pad_id (b l : ℝ) : pad b l = b - l + max (l-b) 0 := by
  unfold pad
  rcases le_total b l with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero]

/-- Use the class code once per socket with the chosen weight. Fill unused budget
    by a uniform code and always reserve weight (1-b) for the empirical type. -/
theorem siteCode [Nonempty A] (c : I → A → ℝ) (w : I → ℝ)
    (hc : ∀ i, Code (c i)) (hw : ∀ i, 0 ≤ w i)
    (g : A → ℝ) (hg : Code g) (b : ℝ) (hb : b ≤ 1) :
    Code (fun a => (1-b) * g a + pad b (∑ i, w i) * log (Fintype.card A)
                             + ∑ i, w i * c i a) := by
  let C : (Unit ⊕ Unit) ⊕ I → A → ℝ :=
    Sum.elim (Sum.elim (fun _ => g) (fun _ _ => log (Fintype.card A))) c
  let W : (Unit ⊕ Unit) ⊕ I → ℝ :=
    Sum.elim (Sum.elim (fun _ => 1-b) (fun _ => pad b (∑ i, w i))) w
  have hC : ∀ j, Code (C j) := by
    rintro ((_|_)|i)
    · exact hg
    · exact uniform A
    · exact hc i
  have hW : ∀ j, 0 ≤ W j := by
    rintro ((_|_)|i)
    · exact sub_nonneg.mpr hb
    · exact le_max_right _ _
    · exact hw i
  have hS : 1 ≤ ∑ j, W j := by
    simp [W, Fintype.sum_sum_type]
    have h : b - ∑ i, w i ≤ pad b (∑ i, w i) := le_max_left _ _
    linarith
  simpa [C, W, Fintype.sum_sum_type] using mixExcess C W hW hS hC

end
end UE

