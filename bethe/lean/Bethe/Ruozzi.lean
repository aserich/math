module
public import Bethe.CubeOne
public import Bethe.Association

@[expose] public section
namespace Bethe.Cube
noncomputable section
open Real Finset
open scoped Classical

variable {n m : ℕ} {I A : Type} [Fintype I] [Fintype A]

def push (a : A) (x : Fin n → A) : Fin (n+1) → A := Fin.cons a x

def marginal (F : (Fin (n+1) → A) → ℝ) (x : Fin n → A) :=
  ∑ a, F (push a x)

theorem sum_marginal (F : (Fin (n+1) → A) → ℝ) :
    (∑ x, marginal F x) = ∑ z, F z := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)) F,Fintype.sum_prod_type]
  unfold marginal
  rw [sum_comm]
  rfl

theorem marginal_nn {F : (Fin (n+1) → A) → ℝ} (h : 0 ≤ F) : 0 ≤ marginal F :=
  fun _ => sum_nonneg fun _ _ => h _

theorem marginal_lsm [DistribLattice A] {F : (Fin (n+1) → A) → ℝ}
    (h : 0 ≤ F) (hl : LSM F) : LSM (marginal F) := by
  intro x y
  unfold marginal
  refine four_functions_theorem_univ _ _ _ _ (fun _ => h _) (fun _ => h _)
    (fun _ => h _) (fun _ => h _) ?_
  intro a b
  have he : push a x ⊓ push b y = push (a ⊓ b) (x ⊓ y) := by
    funext j
    cases j using Fin.cases <;> simp [push]
  have hg : push a x ⊔ push b y = push (a ⊔ b) (x ⊔ y) := by
    funext j
    cases j using Fin.cases <;> simp [push]
  simpa only [he,hg] using hl (push a x) (push b y)

theorem margin_control {F : (Fin (n+1) → Fin m → Bool) → ℝ}
    {f : Fin m → (Fin (n+1) → Bool) → ℝ} (h : 0 ≤ F) (hl : LSM F) (hf : ∀ i, 0 ≤ f i)
    (hb : ∀ X, F X ≤ ∏ i, f i (layer X i)) (Y : Fin n → Fin m → Bool) :
    marginal F Y ≤ ∏ i, marginal (f i) (layer Y i) := by
  let G a := F (push a Y)
  let g (i : Fin m) (b : Bool) := f i (push b (layer Y i))
  have hg : LSM G := by
    intro a b
    have he : push a Y ⊓ push b Y = push (a ⊓ b) Y := by
      funext j
      cases j using Fin.cases <;> simp [push]
    have ht : push a Y ⊔ push b Y = push (a ⊔ b) Y := by
      funext j
      cases j using Fin.cases <;> simp [push]
    simpa only [he,ht] using hl (push a Y) (push b Y)
  refine one_column (G:=G) (f:=g) (fun _ => h _) hg (fun i _ => hf i _) ?_
  intro a
  refine (hb (push a Y)).trans_eq (prod_congr rfl fun i _ => congrArg (f i) ?_)
  funext j
  cases j using Fin.cases <;> simp [push,layer]

theorem summation_fin (F : (Fin n → Fin m → Bool) → ℝ)
    (f : Fin m → (Fin n → Bool) → ℝ) (h : 0 ≤ F) (hl : LSM F) (hf : ∀ i, 0 ≤ f i)
    (hb : ∀ X, F X ≤ ∏ i, f i (layer X i)) :
    (∑ X, F X) ≤ ∏ i, ∑ y, f i y := by
  induction n with
  | zero =>
    simp only [Fintype.sum_unique]
    exact (hb _).trans_eq (prod_congr rfl fun i _ => congrArg (f i) (Subsingleton.elim _ _))
  | succ n ih =>
    have he := ih (marginal F) (fun i => marginal (f i)) (marginal_nn h)
      (marginal_lsm h hl) (fun i => marginal_nn (hf i)) (margin_control h hl hf hb)
    simpa only [sum_marginal] using he

/-- Ruozzi's Boolean summation theorem. Columns have arbitrary finite
names. Each row of the right side is obtained by sorting downwards.
Zeros in either family of weights are allowed. -/
theorem ruozzi (F : (I → Fin m → Bool) → ℝ) (f : Fin m → (I → Bool) → ℝ)
    (h : 0 ≤ F) (hl : LSM F) (hf : ∀ i, 0 ≤ f i)
    (hb : ∀ X, F X ≤ ∏ i, f i (layer X i)) :
    (∑ X, F X) ≤ ∏ i, ∑ y, f i y := by
  let e := Fintype.equivFin I
  let g := Equiv.arrowCongr e.symm (Equiv.refl (Fin m → Bool))
  let p := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp g F]
  simp_rw [← Equiv.sum_comp p (f _)]
  exact summation_fin (fun X => F (g X)) (fun i y => f i (p y))
    (fun _ => h _) (fun _ _ => hl _ _) (fun i _ => hf i _) (fun X => hb (g X))

end
end Bethe.Cube
