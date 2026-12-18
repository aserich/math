module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {A I B : Type} [Fintype A] [Fintype I] [Fintype B]

/-- Costs in nats. A subprobability suffices. -/
def Code (c : A → ℝ) : Prop := ∑ a, exp (-c a) ≤ 1

theorem Code.nonneg {c : A → ℝ} (hc : Code c) (a : A) : 0 ≤ c a := by
  have h : exp (-c a) ≤ 1 :=
    (Finset.single_le_sum (f := fun a => exp (-c a))
      (fun a _ => (exp_pos _).le) (mem_univ a)).trans hc
  simpa using (Real.exp_le_one_iff.mp h)

theorem Code.mono {c e : A → ℝ} (hc : Code c) (h : ∀ a, c a ≤ e a) : Code e :=
  (Finset.sum_le_sum (fun a _ => Real.exp_le_exp.mpr (neg_le_neg (h a)))).trans hc

theorem Code.restrict {c : A → ℝ} (hc : Code c) (g : B → A) (hg : Function.Injective g) :
    Code (fun b => c (g b)) := by
  let f : B ↪ A := ⟨g, hg⟩
  have h : ∑ a ∈ univ.map f, exp (-c a) ≤ ∑ a, exp (-c a) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => (exp_pos _).le)
  rw [Finset.sum_map] at h
  exact h.trans hc

theorem Code.cardBound {c : A → ℝ} (hc : Code c) (t : ℝ) (h : ∀ a, c a ≤ t) :
    (Fintype.card A : ℝ) ≤ exp t := by
  have h' : ∑ _a : A, exp (-t) ≤ 1 :=
    Finset.sum_le_sum (fun a _ => Real.exp_le_exp.mpr (neg_le_neg (h a))) |>.trans hc
  simpa [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos t)] using h'

theorem uniform (A : Type) [Fintype A] [Nonempty A] :
    Code (fun _ : A => log (Fintype.card A)) := by
  have h : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp [Code, exp_neg, exp_log h]

theorem productCode [DecidableEq I] {D : I → Type} [∀ i, Fintype (D i)] (c : ∀ i, D i → ℝ)
    (hc : ∀ i, Code (c i)) : Code (fun x : (∀ i, D i) => ∑ i, c i (x i)) := by
  classical
  unfold Code
  simp_rw [← sum_neg_distrib, exp_sum]
  rw [← Fintype.prod_sum (fun i (a : D i) => exp (-c i a))]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg
      (fun _ _ => (exp_pos _).le))).trans (by rw [mul_one]; exact hc i)

theorem Code.pair {c : A → ℝ} {e : B → ℝ} (hc : Code c) (he : Code e) :
    Code (fun x : A × B => c x.1 + e x.2) := by
  unfold Code
  rw [Fintype.sum_prod_type]
  simp_rw [neg_add, exp_add, ← Finset.mul_sum, ← Finset.sum_mul]
  simpa using mul_le_mul hc he
    (Finset.sum_nonneg (fun _ _ => (exp_pos _).le)) zero_le_one

/-- Jensen by the tangent inequality. -/
theorem expMix (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    exp (∑ i, w i * x i) ≤ ∑ i, w i * exp (x i) := by
  let u := ∑ i, w i * x i
  have h : ∀ i, w i * ((x i - u) + 1) * exp u ≤ w i * exp (x i) := by
    intro i
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    calc
      _ ≤ exp (x i - u) * exp u := mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
      _ = _ := by rw [← exp_add, sub_add_cancel]
  have hh := Finset.sum_le_sum (s := univ) (fun i _ => h i)
  rw [← Finset.sum_mul] at hh
  simp_rw [mul_add, mul_one, mul_sub, sum_add_distrib, sum_sub_distrib,
    ← Finset.sum_mul, hs, one_mul] at hh
  change exp u ≤ _
  simpa [u] using hh

theorem mix (c : I → A → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hc : ∀ i, Code (c i)) :
    Code (fun a => ∑ i, w i * c i a) := by
  unfold Code
  calc
    _ ≤ ∑ a, ∑ i, w i * exp (-c i a) := by
      apply sum_le_sum
      intro a _
      simpa [mul_neg, sum_neg_distrib] using expMix w (fun i => -c i a) hw hs
    _ ≤ ∑ i, w i := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [← Finset.mul_sum]
      simpa using mul_le_mul_of_nonneg_left (hc i) (hw i)
    _ = 1 := hs

end
end UE

