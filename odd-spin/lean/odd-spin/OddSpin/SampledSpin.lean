module
public import OddSpin.SampledProducts
public import OddSpin.DoubleShift

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! The ordinary n-clause spin partition function with no
auxiliary signs at the last level. -/
variable {A : Type} {n : ℕ} {a m : ℝ}
open Twist

def extend (w : (A × A) × (Fin n → A)) := push w.1.1 (push w.1.2 w.2)

lemma add_law [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun w : A × (Fin n → A) => push w.1 w.2)
      (μ.prod (Measure.pi (fun _ => μ))) (Measure.pi (fun _ : Fin (n+1) => μ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0
  have he (x : Fin (n+1) → A) : push (e x).1 (e x).2 = x := by
    change push (x 0) (fun i => x ((0:Fin (n+1)).succAbove i)) = x
    funext i;cases i using Fin.cases <;> simp
  have ho : (fun w : A × (Fin n → A) => push w.1 w.2) = e.symm := by
    funext w
    have := he (e.symm w)
    rw [e.apply_symm_apply] at this
    exact this
  rw [ho]
  exact MeasurePreserving.symm e (measurePreserving_piFinSuccAbove (fun _ => μ) 0)

lemma extend_law [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving extend ((μ.prod μ).prod (Measure.pi (fun _ : Fin n => μ)))
      (Measure.pi (fun _ : Fin (n+2) => μ)) :=
  (add_law μ _).comp (((MeasurePreserving.id μ).prod (add_law μ n)).comp
    (measurePreserving_prodAssoc μ μ _))

def valueAt (a : ℝ) (x : Fin n → ℝ) :=
  ((∏ i, (1+a*x i)) + ∏ i, (1-a*x i))/2

lemma value_equal (x : Fin n → ℝ) (r : Fin n → Bool) :
    valueAt a (fun i => sign (r i)*x i) = partition (fun i => a*x i) r := by
  have h (i) : a*(sign (r i)*x i) = sign (r i)*(a*x i) := by ring
  simp only [valueAt,h,partition,OneStep.up,down]

lemma product_pos (h : OneStep.Small a m) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ a)
    (r : Fin n → Bool) : 0 < OneStep.up x r + down x r := by
  have h₀ (i) : |sign (r i) * x i| ≤ a := by simpa [abs_mul] using hx i
  exact add_pos (Finset.prod_pos fun i _ => by linarith [abs_le.mp (h₀ i), h.small])
    (Finset.prod_pos fun i _ => by linarith [abs_le.mp (h₀ i),h.small])

lemma add_two (h : OneStep.Small a m) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (r : Fin n → Bool) (u v : ℝ) :
    valueAt a (push u (push v (fun i => sign (r i)*x i)))^m =
    partition (fun i => a*x i) r ^ m *
      (1+perturb (mean (fun i => a*x i) r) (a*u) (a*v))^m := by
  let w i := a*x i
  have hs := product_pos h (x:=w) (fun i => h.scaled (hx i)) r
  have he : valueAt a (push u (push v (fun i => sign (r i)*x i))) =
      partition w r * (1+perturb (mean w r) (a*u) (a*v)) := by
    rw [valueAt,Fin.prod_univ_succ, Fin.prod_univ_succ (f:=fun i => 1 - a * _)]
    simp only [push_head,push_tail, Fin.prod_univ_succ]
    have hi (i) : a*(sign (r i)*x i) = sign (r i)*w i := by unfold w;ring
    simp_rw [hi]
    rw [← show (OneStep.up w r + down w r)/2 = partition w r from rfl,
      OneStep.mean, ← append_pair hs]
    unfold OneStep.up down
    ring
  rw [he, scale_rpow (show 0<partition w r by unfold partition;positivity)]

lemma interchange (x y b₁ b₂ b₃ b₄ : ℝ) :
    mix y (mix x b₁ b₃) (mix x b₂ b₄) = mix x (mix y b₁ b₂) (mix y b₃ b₄) := by
  unfold mix; ring

lemma toss_pair (h : OneStep.Small a m) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (q : Fin n → ℝ) (u v e f : ℝ) :
    toss (push u (push v x)) (push e (push f q)) (fun y => valueAt a y ^ m) =
      bg m (fun i => a*x i) q (fun z => two m z (a*u) (a*v) e f) := by
  rw [toss_push,toss_push]
  refine Finset.sum_congr rfl fun r _ => congrArg (OneStep.weight q r * ·) ?_
  dsimp only
  simp_rw [add_two h hx,mul_neg]
  rw [interchange]
  unfold two mix
  ring

end
end OddSpin.Literal
