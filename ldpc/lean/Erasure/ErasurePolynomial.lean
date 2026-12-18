module
public import Erasure.BinaryDecision
public import OnePool.Envelope
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace OnePool.Erasure.Binary
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {ε : ℝ}

def weight (b : Bool) (x : ℝ) : ℝ := if b then x else 1-x
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Polynomial extension also fixes the derivatives at the two endpoints. -/
def polynomial (F : (I → Bool) → ℝ) (x : ℝ) :=
  ∑ s, (∏ j, weight (s j) x) * F s

theorem evaluate (F : (I → Bool) → ℝ) (h : ε ∈ Probability) :
    polynomial F ε = (joint fun _ => coin h).E F := by
  apply sum_congr rfl
  intro s _
  rw [joint_apply]
  rfl

theorem coordinate (F : (I → Bool) → ℝ) (h : ε ∈ Probability) (i : I) :
    (∑ s, (∏ j ∈ univ.erase i, weight (s j) ε) * sign (s i) * F s) =
      (joint fun _ => coin h).E (step F i) := by
  let L : (I → Bool) × Bool → ℝ := fun z =>
    (joint (fun _ : I => coin h)) z.1 * (sign z.2 * F (Function.update z.1 i z.2))
  have hs : (joint fun _ => coin h).E (step F i) = ∑ z, L z := by
    simp only [L,Selection.Dist.E,Fintype.sum_prod_type,Fintype.sum_bool,step,sign]
    refine sum_congr rfl fun s _ => ?_
    norm_num
    ring
  have he (s : I → Bool) (b : Bool) : L (switchAt i (s,b)) =
      coin h b * ((∏ j ∈ univ.erase i, weight (s j) ε) * sign (s i) * F s) := by
    change joint (fun _ : I => coin h) (Function.update s i b) * (sign (s i) *
      F (Function.update (Function.update s i b) i (s i))) = _
    rw [joint_apply,← mul_prod_erase _ _ (mem_univ i), Function.update_self,
      Function.update_idem,Function.update_eq_self]
    have hx : (∏ j ∈ univ.erase i, coin h (Function.update s i b j)) =
        ∏ j ∈ univ.erase i, weight (s j) ε := by
      exact prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (mem_erase.mp hj).1]; rfl
    rw [hx];ring
  rw [hs,← Equiv.sum_comp (switchAt i) L,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  simp_rw [he]
  rw [← sum_mul,Selection.Dist.one,one_mul]

theorem derivative (F : (I → Bool) → ℝ) (h : ε ∈ Probability) :
    HasDerivAt (polynomial F)
      ((joint fun _ => coin h).E fun s => ∑ i, step F i s) ε := by
  have hD (s : I → Bool) (i : I) (_ : i ∈ univ) :
      HasDerivAt (weight (s i)) (sign (s i)) ε := by
    cases s i
    · exact (hasDerivAt_id' ε).const_sub 1
    exact hasDerivAt_id' ε
  have hd := HasDerivAt.fun_sum (u:=univ) (fun s _ =>
    (HasDerivAt.fun_finsetProd (hD s)).mul_const (F s))
  simp only [smul_eq_mul,sum_mul] at hd
  rw [sum_comm] at hd
  simp_rw [coordinate F h] at hd
  rwa [Selection.Dist.sum _ univ (fun s i => step F i s)]

theorem full_support (F : (I → Bool) → ℝ) (h : ∀ i, Monotone (step F i))
    {a b : ℝ} (ha : a ∈ Probability) (hb : b ∈ Probability) :
    polynomial F a + (b-a)*deriv (polynomial F) a ≤ polynomial F b := by
  rw [(derivative F ha).deriv,evaluate F ha,evaluate F hb]
  rcases le_total a b with hl|hl
  · exact add_le_of_le_sub_left (squeeze_F ha hb hl h).1
  have hh := (squeeze_F hb ha hl h).2
  linarith

end
end OnePool.Erasure.Binary
