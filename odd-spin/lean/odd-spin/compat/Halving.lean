-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Split

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Fusion

open PartOneProof.Kernel

open Batch Counts

variable {A : Type}

lemma dyad (G : List A → ℝ) (ho : Sym G) (hg : Represented (defect G))
    (x y : Batch A) (k j : ℕ) :
    increase G x y (2^k*j) (2^k) ≤ ((2^k:ℕ):ℝ) * increase G x y (2^k*j+2^k-1) 1 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have h := ih (j+j+1)
    rw [mul_add,mul_add,mul_one] at h
    rw [pow_succ,Nat.cast_mul,Nat.cast_two,Nat.mul_two,add_mul]
    refine (double_inc G ho hg x y _ _).trans ?_
    have he : 2^k*j+2^k*j+2^k+2^k-1 = 2^k*j+2^k*j+(2^k+2^k)-1 := by omega
    rw [he] at h
    linarith

def direction (G : List A → ℝ) (x y : Batch A) (a : List A) :=
  y.avg (fun b => G (a++b)) - x.avg (fun b => G (a++b))

lemma single_step (G : List A → ℝ) (ho : Sym G) (x y : Batch A) (n : ℕ) :
    increase G x y n 1 = (x.rep n).avg (direction G x y) := by
  unfold increase mixed direction
  rw [avg_sub]
  simp only [avg_merge, rep,avg_empty,List.append_nil]
  rw [avg_swap x]
  congr 1
  congr 1; funext a
  congr 1; funext b
  exact ho List.perm_append_comm

lemma dyadic_tangent (G : List A → ℝ) (ho : Sym G) (hg : Represented (defect G))
    (x y : Batch A) (k : ℕ) :
    (y.rep (2^k)).avg G - (x.rep (2^k)).avg G ≤
      ((2^k:ℕ):ℝ) * (x.rep (2^k-1)).avg (direction G x y) := by
  have he := dyad G ho hg x y k 0
  rw [mul_zero,zero_add,single_step _ ho] at he
  simpa only [increase,mixed,zero_add,avg_merge,show ∀ z : Batch A, z.rep 0 = empty A from
    fun _ => rfl,avg_empty,List.nil_append,List.append_nil] using he

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
