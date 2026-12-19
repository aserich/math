module
public import Occupy.Collision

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
def intensity (d k q l : ℕ) := traceMass d k q l / (2*l:ℝ)

namespace Paint
variable [NeZero l]

theorem collision_mass (hk : 0 < k) (hT : T.card ≤ M) :
    (∑ X ∈ p.tries l with ¬Fresh T X, p.trial X) ≤ (collisionCost d k M l:ℝ)/m := by
  let S := (p.tries l).filter (fun X => ¬Fresh T X)
  have he : m ≤ d*n := by
    rw [p.size]
    exact Nat.le_mul_of_pos_right _ hk
  have hh : S.card*m ≤ collisionCost d k M l * m^(2*l) := by
    refine le_trans (Nat.mul_le_mul_right m (card_le_card ?_))
      (collision_bound T hT l he p.n_le)
    exact fun X hX => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hX).2⟩
  have hm := p.hm
  refine (sum_le_card_nsmul S _ _ (fun X _ => p.trial_le X)).trans ?_
  rw [nsmul_eq_mul,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hh

omit [Fintype C] in
theorem cycle_nn (T : Pattern n d m k) (l : ℕ) : 0 ≤ p.cycleMass T l :=
  sum_nonneg fun _ _ => base_nn _ _

theorem cycle_le (T : Pattern n d m k) (l : ℕ) [NeZero l] :
    p.cycleMass T l ≤ intensity d k (Fintype.card C) l := by
  have hl := NeZero.pos l
  rw [intensity,le_div_iff₀ (by positivity),mul_comm,p.cycleMass_eq,← p.try_total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => p.trial_nn _

theorem cycle_gap (hk : 0 < k) (hT : T.card ≤ M) :
    |p.cycleMass T l - intensity d k (Fintype.card C) l| ≤
      (collisionCost d k M l:ℝ) / m := by
  have hl : (1:ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (p.cycle_le T l))]
  refine le_trans (le_mul_of_one_le_left (sub_nonneg.mpr (p.cycle_le T l))
    (show (1:ℝ) ≤ 2*l by linarith)) ?_
  rw [mul_sub,p.cycleMass_eq,intensity,mul_div_cancel₀ _ (by linarith),← p.try_total,
    ← sum_filter_add_sum_filter_not (p.tries l) (Fresh T) p.trial,add_sub_cancel_left]
  exact p.collision_mass hk hT
end Paint
end
end Occupy
