module
public import Occupy.Crossing

@[expose] public section
namespace Occupy
open Real Set Filter Topology
noncomputable section

open Finset

variable {I A : Type*} [Fintype I] [Fintype A]

def mismatch (x y : I → ℝ) := ∑ i, x i * (1-y i)
def typical (I : Type*) [Fintype I] (p : ℝ) := (Fintype.card I:ℝ)*p*(1-p)

theorem mm_eq (x y : I → ℝ) (p : ℝ)
    (hx : ∑ i, x i = (Fintype.card I:ℝ)*p)
    (hy : ∑ i, y i = (Fintype.card I:ℝ)*p) :
    typical I p - mismatch x y = ∑ i, (x i-p)*(y i-p) := by
  unfold typical mismatch
  simp_rw [mul_sub,sub_mul,mul_one,sum_sub_distrib,← sum_mul,← mul_sum,hx,hy]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  ring

/-- Positive first overlap moment for any fixed instance.
The sum includes all ordered pairs including the diagonal. -/
theorem overlap (X : A → I → ℝ) (p : ℝ)
    (hw : ∀ a, ∑ i, X a i = (Fintype.card I:ℝ)*p) :
    (∑ a, ∑ b, (typical I p - mismatch (X a) (X b))) =
      ∑ i, (∑ a, (X a i-p))^2 := by
  simp_rw [fun a b => mm_eq (X a) (X b) p (hw a) (hw b)]
  conv_lhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sq,sum_mul_sum]

theorem transfer (J : Type*) [Fintype J] (d : J → ℝ) (h : 0 ≤ ∑ i, d i) (R : ℝ) :
    R*(∑ i, if R ≤ -d i then (1:ℝ) else 0) ≤ ∑ i, max (d i) 0 := by
  rw [mul_sum]
  apply le_trans _ (sub_le_self _ h)
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  split
  · have q := le_max_right (d i) 0
    linarith
  · have q := le_max_left (d i) 0
    linarith

/-- The tail on the dissimilar side costs at most the weighted first
moment on the similar side. No distribution of instances is assumed. -/
theorem opposite (X : A → I → ℝ) (p : ℝ)
    (hw : ∀ a, ∑ i, X a i = (Fintype.card I:ℝ)*p) (R : ℝ) :
    R*(∑ a, ∑ b, if typical I p + R ≤ mismatch (X a) (X b) then (1:ℝ) else 0)
      ≤ ∑ a, ∑ b, max (typical I p - mismatch (X a) (X b)) 0 := by
  let d := fun h : A × A => typical I p - mismatch (X h.1) (X h.2)
  have h : 0 ≤ ∑ i, d i := by
    rw [Fintype.sum_prod_type]
    unfold d
    rw [overlap X p hw]
    exact sum_nonneg fun i _ => sq_nonneg _
  have g := transfer (A × A) d h R
  have e (x y : ℝ) : (R ≤ -(x-y)) = (x+R ≤ y) := propext (by constructor <;> intro h <;> linarith)
  simp only [d,Fintype.sum_prod_type,e] at g
  exact g

end
end Occupy

