module
public import Occupy.CycleBound

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}
variable {C : Type} [Fintype C] [DecidableEq C] {w : C → ℕ}
variable {e : Ports n d ≃ Ports m k}
variable (p : Paint n d m k w)

open scoped Classical

def activity (d k q L : ℕ) (u : ℕ → ℝ) :=
  ∑ j ∈ range L, u (j+1) * intensity d k q (j+1)

def allowance (d k M L : ℕ) (u : ℕ → ℝ) :=
  ∑ j ∈ range L, |u (j+1)| * collisionCost d k M (j+1)

def ceiling (d k q L : ℕ) (u : ℕ → ℝ) :=
  ∑ j ∈ range L, |u (j+1) * intensity d k q (j+1)|

theorem ceiling_nn (d k q L : ℕ) (u : ℕ → ℝ) : 0 ≤ ceiling d k q L u :=
  sum_nonneg fun _ _ => abs_nonneg _

namespace Paint
def ready (L : ℕ) (T : Pattern n d m k) :=
  (short n d m k L).filter (fun R => apart T R ∧ agrees R p.f p.g)

omit [Fintype C] in
theorem in_ready : U ∈ p.ready L T ↔ Short L U ∧ apart T U ∧ agrees U p.f p.g := by
  rw [ready,mem_filter,in_short]

omit [Fintype C] in
theorem ready_sum (T : Pattern n d m k) (L : ℕ) (u : ℕ → ℝ) :
    (∑ R ∈ p.ready L T, u (spanLen R) * baseProb p.f R) =
      ∑ j ∈ range L, u (j+1) * p.cycleMass T (j+1) := by
  rw [ready,sum_filter,short_sum]
  apply sum_congr rfl
  intro j _
  rw [cycleMass,mul_sum,← filter_filter]
  conv_rhs => rw [sum_filter]
  exact sum_congr rfl fun R h => by rw [(mem_filter.mp h).2.len]

theorem ready_gap (hk : 0 < k) (ht : T.card ≤ M) (L : ℕ) (u : ℕ → ℝ) :
    |(∑ R ∈ p.ready L T, u (spanLen R) * baseProb p.f R) -
     activity d k (Fintype.card C) L u| ≤ allowance d k M L u / m := by
  rw [p.ready_sum,activity,← sum_sub_distrib,allowance,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [← mul_sub,abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (p.cycle_gap hk ht) (abs_nonneg _)

theorem ready_abs (T : Pattern n d m k) (L : ℕ) (u : ℕ → ℝ) :
    (∑ R ∈ p.ready L T, |u (spanLen R) * baseProb p.f R|) ≤
      ceiling d k (Fintype.card C) L u := by
  have he (R : Pattern n d m k) : |u (spanLen R) * baseProb p.f R| = |u (spanLen R)| * baseProb p.f R := by
    rw [abs_mul,abs_of_nonneg (base_nn _ _)]
  simp_rw [he]
  rw [p.ready_sum T L (fun i => |u i|)]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((p.cycle_le T (j+1)).trans (le_abs_self _)) (abs_nonneg _)

end Paint
end
end Occupy
