module
public import Occupy.Word

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {C : Type} [Fintype C]

def circular (K : C → C → ℝ) (l : ℕ) [NeZero l] :=
  ∑ z : ZMod l → C, ∏ i, K (z i) (z (i+1))

def chain (K : C → C → ℝ) (n : ℕ) (a b : C) :=
  ∑ z : Fin n → C, ∏ i : Fin (n+1), K (Fin.cons (α:=fun _ => C) a z i) (Fin.snoc (α:=fun _ => C) z b i)

theorem chain_start (K : C → C → ℝ) (a b : C) : chain K 0 a b = K a b := by
  rw [chain,Fintype.sum_unique,Fin.prod_univ_one,Fin.cons_zero]
  exact congrArg (K a) (Fin.snoc_last (α:=fun _ => C) b (default : Fin 0 → C))

theorem chain_step (K : C → C → ℝ) (n : ℕ) (a b : C) :
    chain K (n+1) a b = ∑ c, K a c * chain K n c b := by
  rw [chain,← (Fin.consEquiv (n:=n) (fun _ => C)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [chain,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [Fin.consEquiv_apply,← Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ]
  simp only [Fin.cons_succ,Fin.cons_zero]

omit [Fintype C] in
theorem cons_next (a : C) (z : Fin n → C) (i : Fin (n+1)) :
    Fin.cons (α:=fun _ => C) a z (i+1) = Fin.snoc (α:=fun _ => C) z a i := by
  induction i using Fin.lastCases with
  | last => rw [Fin.last_add_one,Fin.cons_zero,Fin.snoc_last]
  | cast j =>
    have h : j.castSucc + 1 = j.succ := by
      apply Fin.ext
      rw [Fin.val_add_one,ite_eq_right (Fin.castSucc_ne_last _)]
      rfl
    rw [h,Fin.cons_succ,Fin.snoc_castSucc]

theorem circular_chain (K : C → C → ℝ) (n : ℕ) :
    circular K (n+1) = ∑ a, chain K n a a := by
  change (∑ z : Fin (n+1) → C, ∏ i, K (z i) (z (i+1))) = _
  rw [← (Fin.consEquiv (n:=n) (fun _ => C)).sum_comp,Fintype.sum_prod_type]
  simp only [chain,Fin.consEquiv_apply,cons_next]
end
end Occupy
