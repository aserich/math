module
public import UE.Main
public import UE.Fibers

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {I J C A : Type} [Fintype I] [Fintype J] [Fintype C] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq C] [DecidableEq A]

omit [DecidableEq I] in
theorem countFiber {x : I → C} {n : C → ℕ} (h : Counts x n) (a : C) :
    Fintype.card (Fiber x a) = n a := by
  have he := h (fun b => if a = b then 1 else 0)
  rw [← Fintype.sum_fiberwise x] at he
  have hc : ∀ b, (∑ i : Fiber x b, if a = x i.val then (1:ℝ) else 0) =
      if a = b then (Fintype.card (Fiber x b) : ℝ) else 0 := by
    intro b
    have hs : ∀ i : Fiber x b, x i.val = b := fun i => i.property
    simp_rw [hs]
    split <;> simp_all
  simp_rw [hc] at he
  simpa [mul_ite] using he

theorem counted {x : I → C} {y : J → C} {n : C → ℕ} (h : Counts x n) (g : Counts y n) :
    Fintype.card (Match x y) = ∏ a, (n a).factorial := by
  rw [matchingCount x y (fun a => (countFiber h a).trans (countFiber g a).symm)]
  exact Finset.prod_congr rfl fun a _ => by rw [countFiber h a]

def margins (m : C × A → ℕ) (j : C) : ℕ := total (fun a => m (j,a))

omit [DecidableEq I] [DecidableEq C] [DecidableEq A] in
theorem firstMargin {x : I → C × A} {m : C × A → ℕ} (h : Counts x m) :
    Counts (fun i => (x i).1) (margins m) := by
  intro f
  have ht := h (fun p => f p.1)
  rw [Fintype.sum_prod_type] at ht
  simp only [← Finset.sum_mul, ← Nat.cast_sum] at ht
  exact ht

/-- Splitting the wiring once more, according to the label, gives the
    exact probability of realizing a specified pair of endpoint assignments. -/
theorem compatible {x : I → C × A} {y : J → C × A} {m : C × A → ℕ}
    (h : Counts x m) (g : Counts y m) :
    (Fintype.card (Match x y) : ℝ) /
      Fintype.card (Match (fun i => (x i).1) (fun j => (y j).1)) = wiringRatio m := by
  rw [counted h g, counted (firstMargin h) (firstMargin g)]
  simp only [Nat.cast_prod, Fintype.prod_prod_type, wiringRatio, margins, Finset.prod_div_distrib]

end
end UE

