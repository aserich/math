module
public import Cycles.Chain

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real
open scoped Classical

namespace Greedy

variable {A J : Type} [Fintype A] [DecidableEq A] [LinearOrder J]

def key (p : A → ℝ) (r : A → J) (i : A) := toLex (OrderDual.toDual (p i),r i)
def prior (p : A → ℝ) (r : A → J) (i : A) := before (key p r) univ i
def cut (p : A → ℝ) (z : ℝ) := univ.filter (fun i => z ≤ p i)

def delta (H : Finset A → ℝ) (p : A → ℝ) (r : A → J) (i : A) :=
  H (insert i (prior p r i)) - H (prior p r i)

omit [Fintype A] [DecidableEq A] [LinearOrder J] in
theorem key_inj (p : A → ℝ) {r : A → J} (hr : Function.Injective r) :
    Function.Injective (key p r) :=
  fun _ _ h => hr (congrArg Prod.snd (toLex.injective h))

omit [Fintype A] [DecidableEq A] in
theorem key_lt {p : A → ℝ} {r : A → J} {i j : A} :
    key p r j < key p r i ↔ p i < p j ∨ p i = p j ∧ r j < r i := by
  simp only [key,Prod.Lex.toLex_lt_toLex,OrderDual.toDual_lt_toDual,
    OrderDual.toDual.injective.eq_iff,eq_comm]

omit [DecidableEq A] in
@[simp] theorem mem_prior {p : A → ℝ} {r : A → J} {i j : A} :
    j ∈ prior p r i ↔ p i < p j ∨ p i = p j ∧ r j < r i := by
  simp [prior,key_lt]

omit [DecidableEq A] in
@[simp] theorem mem_cut {p : A → ℝ} {z : ℝ} {i : A} : i ∈ cut p z ↔ z ≤ p i := by
  simp [cut]

theorem greedy_cut (H : Finset A → ℝ) (p : A → ℝ) (r : A → J) (hr : Function.Injective r)
    (z : ℝ) :
    H (cut p z) = H ∅ + ∑ i, (if z ≤ p i then (1:ℝ) else 0) * delta H p r i := by
  have hc : ∀ i ∈ cut p z, ∀ j, key p r j < key p r i → j ∈ cut p z := by
    intro i hi j hj
    exact mem_cut.mpr ((mem_cut.mp hi).trans ((key_lt.mp hj).elim LT.lt.le fun h => h.1.le))
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  have h := telescope_cut (key p r) (key_inj _ hr) _ hc H
  change H (cut p z) = H ∅ + ∑ i ∈ cut p z, _
  rw [add_comm]
  exact (sub_eq_iff_eq_add.mp h.symm)

theorem greedy_bound (H : Finset A → ℝ) (p : A → ℝ) (r : A → J) (hr : Function.Injective r)
    (s : Finset A)
    (hc : ∀ i ∈ s, H (insert i (prior p r i) ∩ s) + H (prior p r i) ≤
        H (insert i (prior p r i)) + H (prior p r i ∩ s)) :
    H s ≤ H ∅ + ∑ i, (if i ∈ s then (1:ℝ) else 0) * delta H p r i := by
  have h := telescope (key p r) (key_inj _ hr) univ (fun t => H (t ∩ s))
  rw [univ_inter,empty_inter] at h
  rw [add_comm,← sub_le_iff_le_add,← h]
  apply sum_le_sum
  intro i _
  change H (insert i (prior p r i) ∩ s) - H (prior p r i ∩ s) ≤ _
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi,one_mul,delta]
    linarith only [hc i hi]
  · have he : insert i (prior p r i) ∩ s = prior p r i ∩ s := by
      ext j
      by_cases e : j = i <;> simp [e,hi]
    rw [he,sub_self,ite_eq_right hi,zero_mul]

/-- Among couplings supported on the given rows, sorting all columns together
increases the expected payoff whenever the greedy increments dominate. -/
theorem rearrange {Y : Type} [Fintype Y] (d : Dist Y) (g : Grid)
    (v : Y → Finset A) (H : Finset A → ℝ) (p : A → ℝ) (r : A → J)
    (hr : Function.Injective r)
    (hp : ∀ i, d.E (fun y => if i ∈ v y then 1 else 0) = p i)
    (hg : ∀ i, p i ∈ g.pts)
    (hc : ∀ y, ∀ i ∈ v y, H (insert i (prior p r i) ∩ v y) + H (prior p r i) ≤
        H (insert i (prior p r i)) + H (prior p r i ∩ v y)) :
    d.E (fun y => H (v y)) ≤ g.law.E (fun u => H (cut p u.val)) := by
  refine (d.mono fun y => greedy_bound H p r hr (v y) (hc y)).trans_eq ?_
  simp_rw [greedy_cut H p r hr]
  rw [Dist.add,Dist.const,Dist.sum,Dist.add,Dist.const,Dist.sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Dist.right,Dist.right,hp,g.cdf (hg i)]

end Greedy
end
end Cycles
