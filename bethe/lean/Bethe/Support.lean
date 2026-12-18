module
public import Bethe.Levels
public import Bethe.Functional

@[expose] public section
namespace Bethe.Support
noncomputable section
open Finset Real Greedy Levels
open scoped Classical

variable {X : Type} [Fintype X] [LinearOrder X] [OrderBot X]
  {H : X → X → ℝ} {P Q : Dist X} {D : ℝ}


/-- Split a Monge payoff into two unary payments. The split depends on
the two mixed actions. Its constraint is tight on the joint quantile. -/
def assign (P Q : Dist X) (i : Bool) := if i then P else Q

def pair (H : X → X → ℝ) (y : Bool → X) := H (y true) (y false)

def cost (H : X → X → ℝ) (P Q : Dist X) (k : Col Bool X) :=
  Greedy.delta (pair H ∘ state) (marg (assign P Q)) (toLex : Bool × X → Lex (Bool × X)) k

def one (H : X → X → ℝ) (P Q : Dist X) (i : Bool) (x : X) :=
  pair H (state ∅) / 2 + ∑ a, (if a ≤ x then (1:ℝ) else 0)*cost H P Q (i,a)

def payment (H : X → X → ℝ) (P Q : Dist X) (x : X) :=
  (one H P Q true x + one H Q P false x)/2

omit [OrderBot X] in
theorem respect (P Q : Dist X) :
    Respects (marg (assign P Q)) (toLex : Bool × X → Lex (Bool × X)) :=
  respects _ fun _ _ _ h => Prod.Lex.right _ h

theorem both (H : X → X → ℝ) (P Q : Dist X) (y : Bool → X) :
    pair H (state ∅) + ∑ k : Col Bool X,
      (if k.2 ≤ y k.1 then (1:ℝ) else 0)*cost H P Q k =
    one H P Q true (y true) + one H P Q false (y false) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,one,one]
  dsimp only
  ring

theorem upper (h : Attractive (pair H)) (P Q : Dist X) (x y : X) :
    H x y ≤ one H P Q true x + one H P Q false y := by
  let a : Bool → X := fun i => if i then x else y
  exact (linear (pair H) h toLex.injective (respect P Q) a).trans_eq (both H P Q a)

theorem sharp (H : X → X → ℝ) (P Q : Dist X) {z : ℝ} (hz : z ≤ 1) :
    H (P.draw z) (Q.draw z) = one H P Q true (P.draw z) + one H P Q false (Q.draw z) := by
  let a (i : Bool) := (assign P Q i).draw z
  have hh := greedy_cut (pair H ∘ state) (marg (assign P Q))
    (toLex : Bool × X → Lex (Bool × X)) toLex.injective z
  rw [Function.comp_apply,common _ _ hz] at hh
  have he (k : Col Bool X) : z ≤ marg (assign P Q) k ↔ k.2 ≤ a k.1 :=
    (Dist.draw_ge _ _ hz _).symm
  simp only [he] at hh
  exact hh.trans (both H P Q a)

theorem pay_upper (h : Attractive (pair H)) (hs : ∀ x y, H x y = H y x) (P Q : Dist X)
    (x y : X) : H x y ≤ payment H P Q x + payment H Q P y := by
  unfold payment
  linarith only [upper h P Q x y,upper h Q P y x,hs x y]

theorem pay_sharp (hs : ∀ x y, H x y = H y x) (P Q : Dist X) {z : ℝ} (hz : z ≤ 1) :
    H (P.draw z) (Q.draw z) = payment H P Q (P.draw z) + payment H Q P (Q.draw z) := by
  unfold payment
  linarith only [sharp H P Q hz,sharp H Q P hz,hs (P.draw z) (Q.draw z)]

def size (X : Type) [Fintype X] (D : ℝ) := D/2 + (Fintype.card X:ℝ)*(2*D)

theorem cost_abs (h : ∀ x y, |H x y| ≤ D) (P Q : Dist X) (k : Col Bool X) :
    |cost H P Q k| ≤ 2*D := by
  rw [two_mul,cost,Greedy.delta]
  exact (abs_sub _ _).trans (add_le_add (h _ _) (h _ _))

theorem one_abs (h : ∀ x y, |H x y| ≤ D) (P Q : Dist X) (i : Bool) (x : X) :
    |one H P Q i x| ≤ size X D := by
  rw [one,size]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact div_le_div_of_nonneg_right (h _ _) (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (sum_le_sum (g:=fun _ => 2*D) (fun a _ => ?_)) ?_
  · split
    · rw [one_mul]; exact cost_abs h P Q _
    rw [zero_mul,abs_zero]; linarith only [(abs_nonneg _).trans (h a a)]
  simp

theorem pay_abs (h : ∀ x y, |H x y| ≤ D) (P Q : Dist X) (x : X) :
    |payment H P Q x| ≤ size X D := by
  rw [payment,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans ((add_le_add (one_abs h P Q true x)
    (one_abs h Q P false x)).trans_eq (by ring))

end
end Bethe.Support
