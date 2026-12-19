module
public import Occupy.Packets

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
def radius (d k q L : ℕ) (u : ℕ → ℝ) :=
  ceiling d k q L u * exp (2*L)

theorem radius_nn (d k q L : ℕ) (u : ℕ → ℝ) : 0 ≤ radius d k q L u :=
  mul_nonneg (ceiling_nn _ _ _ _ _) (exp_pos _).le

namespace Paint

theorem ordered_zero (L : ℕ) (u : ℕ → ℝ) (hv : Valid T p.f p.g) :
    0 ≤ p.ordered L u 0 T ∧ p.ordered L u 0 T ≤ inflation p.f T := by
  rw [ordered]
  refine ⟨mul_nonneg hv.inflation_pos.le (av_nonneg fun _ _ => ?_),?_⟩
  · simp only [packet,ord_zero]
    split <;> norm_num
  apply mul_le_of_le_one_right hv.inflation_pos.le
  apply av_le (hv.nonempty p.balanced)
  intro e _
  simp only [packet,ord_zero]
  split <;> norm_num

theorem ordered_bound (L : ℕ) (u : ℕ → ℝ) (j : ℕ) (ht : Thin T) (hv : Valid T p.f p.g) :
    |p.ordered L u j T| ≤ exp T.card * (radius d k (Fintype.card C) L u)^j := by
  induction j generalizing T with
  | zero =>
    obtain ⟨ha,hb⟩ := p.ordered_zero L u hv
    rw [abs_of_nonneg ha,pow_zero,mul_one]
    exact hb.trans hv.inflation_exp
  | succ j ih =>
    let R := radius d k (Fintype.card C) L u
    have hr : 0 ≤ R := radius_nn _ _ _ _ _
    let B := exp T.card * exp (2*L) * R^j
    have hb : 0 ≤ B := by unfold B; positivity
    rw [p.ordered_step L u j ht hv]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have he : exp T.card * R^(j+1) = ceiling d k (Fintype.card C) L u * B := by
      unfold B R radius
      rw [pow_succ]
      ring
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.ready_abs T L u) hb)
    rw [sum_mul]
    apply sum_le_sum
    intro U hu
    obtain ⟨hs,ha,hc⟩ := p.in_ready.mp hu
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (ih (ht.join hs.1.thin ha) (ha.valid hv (hs.1.valid hc))).trans ?_
    unfold B
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr j)
    rw [← exp_add]
    exact exp_le_exp.mpr (by
      exact_mod_cast (card_union_le T U).trans (Nat.add_le_add_left hs.card T.card))

theorem ordered_lower (L : ℕ) (u : ℕ → ℝ) (hv : Valid T p.f p.g)
    (ht : T.card ≤ M) (hm : 2*(M+2*L) ≤ m) :
    1 - errorCount d k M L / (m:ℝ) ≤ p.ordered L u 0 T := by
  let S := extW p.f p.g T
  have he : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr (hv.nonempty p.balanced)
  have hg (e : Ports n d ≃ Ports m k) :
      packet L u 0 T e = 1 - (if ¬Clean L T e then (1:ℝ) else 0) := by
    by_cases h : Clean L T e <;> simp [packet,h]
  rw [ordered]
  refine le_trans ?_ (le_mul_of_one_le_left
    (av_nonneg (f:=packet L u 0 T) (S:=S) fun e _ => by
      rw [hg]; split <;> norm_num) hv.inflation_ge)
  rw [av_congr (fun e _ => hg e),av_sub,av_const (hv.nonempty p.balanced),av,sum_boole]
  have h := dirty_count ht hm p.balanced p.lower
  apply sub_le_sub_left
  rw [div_le_div_iff₀ he (show (0:ℝ)<m by exact_mod_cast p.hm),mul_comm _ (m:ℝ)]
  exact_mod_cast h

end Paint
end
end Occupy
