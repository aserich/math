import HalfBit
open Real Finset Filter Topology
open scoped symmDiff
noncomputable section
namespace Codes.Pools
variable {n : ℕ}

open scoped Classical
open Selection
theorem uniform_fibre {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] (f : X → Y) :
    OnePool.conditionalEntropy (Selection.Dist.uniform X) (fun x => atom (f x)) =
      (Selection.Dist.uniform X).E (fun x => log (univ.filter fun z => f z = f x).card) := by
  let c := (Fintype.card X : ℝ)⁻¹
  have hc : c ≠ 0 := by unfold c;positivity
  have he (y : Y) : ∑ j : X, c * atom (f j) y =
      ((univ.filter fun j => f j = y).card : ℝ)*c := by
    change ∑ j : X, c * (if f j = y then 1 else 0) = _
    simp [mul_ite,← sum_filter]
  rw [OnePool.conditionalEntropy,sum_neg_distrib,sum_comm,← sum_neg_distrib,Selection.Dist.E]
  apply sum_congr rfl
  intro i _
  rw [← sum_neg_distrib,sum_eq_single (f i)]
  · change -(c * atom (f i) (f i) * log ((c * atom (f i) (f i)) /
      (∑ j, c * atom (f j) (f i)))) = c * _
    rw [he,show atom (f i) (f i) = 1 by change (if f i = f i then (1:ℝ) else 0) = _;simp,mul_one, mul_comm _ c,
      div_mul_eq_div_div,div_self hc,one_div,log_inv,mul_neg,neg_neg]
  · intro y _ h
    have hy : atom (f i) y = 0 := by
      change (if f i = y then (1:ℝ) else 0) = _
      simp [Ne.symm h]
    simp [hy]
  · simp

set_option maxHeartbeats 600000 in
theorem shannon :
    Tendsto (fun n => (Selection.Dist.uniform (Wiring n)).E
      (fun e => OnePool.conditionalEntropy (Selection.Dist.uniform (Labels n))
        (fun z => atom (parity e z))) / (2*n) / log 2) atTop (𝓝 0) := by
  refine true_entropy.congr (fun n => ?_)
  unfold entropyRate
  congr 2
  apply Selection.Dist.eq
  intro e
  rw [uniform_fibre (parity e)]
  apply Selection.Dist.eq
  intro x
  have fe : fibre e x = univ.filter (fun z => parity e z = parity e x) := by ext z; simp [fibre]
  rw [fe]
  congr 3; ext; simp
end Codes.Pools
