-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Retain

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Counts

variable {α : Type} [Fintype α]

/-- k independent items, in sample order. -/
def sampling (P : FiniteLaw α) : ℕ → (List α → ℝ) → ℝ
  | 0,G => G []
  | k+1,G => P.expect (fun a => sampling P k (fun xs => G (a::xs)))

lemma samp_const (P : FiniteLaw α) (k : ℕ) (c : ℝ) :
    sampling P k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sampling,ih,FiniteLaw.expect_const]

lemma samp_add (P : FiniteLaw α) (k : ℕ) (G H : List α → ℝ) :
    sampling P k (fun xs => G xs + H xs) = sampling P k G + sampling P k H := by
  induction k generalizing G H with
  | zero => rfl
  | succ k ih =>
    rw [sampling,sampling,sampling,← FiniteLaw.expect_add]
    exact P.expect_congr fun _ => ih _ _

lemma samp_mul (P : FiniteLaw α) (k : ℕ) (d : ℝ) (G : List α → ℝ) :
    sampling P k (fun xs => d*G xs) = d*sampling P k G := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rw [sampling,sampling,← FiniteLaw.expect_mul_left]
    exact P.expect_congr fun _ => ih _

lemma samp_sub (P : FiniteLaw α) (k : ℕ) (G H : List α → ℝ) :
    sampling P k (fun xs => G xs - H xs) = sampling P k G - sampling P k H := by
  simp only [sub_eq_add_neg, ← neg_one_mul (H _)]
  rw [samp_add,samp_mul,neg_one_mul]

lemma samp_len (P : FiniteLaw α) (k : ℕ) :
    sampling P k (fun xs => (xs.length:ℝ)) = k := by
  induction k with
  | zero => simp [sampling]
  | succ k ih =>
    simp only [sampling,List.length_cons,Nat.cast_succ,samp_add,samp_const,ih,
      FiniteLaw.expect_const]

lemma samp_bound (P : FiniteLaw α) (k : ℕ) {G : List α → ℝ} {D : ℝ}
    (h : ∀ xs, xs.length = k → |G xs| ≤ D) :
    |sampling P k G| ≤ D := by
  induction k generalizing G with
  | zero => exact h [] rfl
  | succ k ih =>
    rw [sampling]
    apply FiniteLaw.abs_expect_le
    exact fun a => ih (fun xs hx => h (a::xs) (by simp [hx]))

lemma samp_abs (P : FiniteLaw α) (k : ℕ) {G H : List α → ℝ}
    (h : ∀ xs, |G xs| ≤ H xs) :
    |sampling P k G| ≤ sampling P k H := by
  induction k generalizing G H with
  | zero => exact h []
  | succ k ih =>
    rw [sampling,sampling]
    refine abs_le.mpr ⟨?_,?_⟩
    · rw [← FiniteLaw.expect_neg]
      exact P.expect_mono (fun a => (abs_le.mp
        (ih (G := fun xs => G (a::xs)) (H := fun xs => H (a::xs)) (fun _ => h _))).1)
    · exact P.expect_mono (fun a => (abs_le.mp
        (ih (G := fun xs => G (a::xs)) (H := fun xs => H (a::xs)) (fun _ => h _))).2)

def randomLength (r : ℝ≥0) (P : FiniteLaw α) (G : List α → ℝ) :=
  ∫ k, sampling P k G ∂poissonMeasure r

omit [Fintype α] in
lemma Regular.bound {G : List α → ℝ} {B : ℝ} (h : Regular G B) (xs : List α) :
    |G xs| ≤ B * xs.length := by
  induction xs with
  | nil => simp [h.zero]
  | cons a xs ih =>
    rw [List.length_cons,Nat.cast_succ,mul_add,mul_one,add_comm]
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (h.cost a xs)) |>.trans (add_le_add le_rfl ih)

lemma Regular.sample_bound {G : List α → ℝ} {B : ℝ} (h : Regular G B)
    (P : FiniteLaw α) (k : ℕ) :
    |sampling P k G| ≤ B*k :=
  samp_bound P k fun xs hx => by rw [← hx]; exact h.bound xs

lemma Regular.integrable {G : List α → ℝ} {B : ℝ} (h : Regular G B)
    (r : ℝ≥0) (P : FiniteLaw α) :
    Integrable (fun k => sampling P k G) (poissonMeasure r) :=
  ((poisson_integrable_count r).const_mul B).mono'
    (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun k => by rw [Real.norm_eq_abs]; exact h.sample_bound P k)

end Counts

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
