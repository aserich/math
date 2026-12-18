module
public import UE.Market

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}

namespace Market
variable (d : Market k)

theorem covered (x : Table V m k) (S : Finset V) :
    (∑ e, inside (x e) S) ≤ ∑ v, d.meanLoad x v * token v S := by
  have ht : (0:ℝ) < d.T := Nat.cast_pos.mpr d.hT
  apply le_of_mul_le_mul_left _ ht
  have hh (t) : (∑ e, inside (x e) S) ≤ ∑ v, d.votes x v t * token v S := by
    rw [d.votes_test x t (fun v => token v S)]
    apply sum_le_sum
    intro e _
    unfold inside
    split
    next h => simp [token,h]
    exact ((token_gain _).bounds _).1
  have he := sum_le_sum (s := range d.T) (fun t _ => hh t)
  rw [sum_const,card_range,nsmul_eq_mul,sum_comm (s := range d.T) (t := univ)] at he
  simp only [← Finset.sum_mul,votes_total] at he
  simpa only [Finset.mul_sum,mul_assoc] using he

theorem hall_le_bill (x : Table V m k) : hall d.b x ≤ d.bill x := by
  apply peak_le
  intro S
  have he : d.b * (S.card:ℝ) = ∑ v, d.b * token v S := by
    rw [← Finset.mul_sum]
    simp [token]
  change balance x d.b S ≤ _
  rw [balance_apply,neg_mul,he,add_comm,← sub_eq_add_neg]
  refine le_trans (sub_le_sub (d.covered x S) le_rfl) ?_
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro v _
  rw [← sub_mul]
  unfold token
  split
  · rw [mul_one]; exact le_max_left ..
  rw [mul_zero]; exact le_max_right ..

theorem round_bound (x : Table V m k) :
    ∃ t < d.T, d.bill x ≤ d.payoff x t + d.regret x := by
  let u (v : V) : ℝ := if d.b ≤ d.meanLoad x v then 1 else 0
  have hu (v) : 0 ≤ u v ∧ u v ≤ 1 := by unfold u;split <;> simp
  have hh : (∑ v, 2*d.γ * ∑ t ∈ range d.T,
      (u v - d.bid x t v)*(d.votes x v t - d.b)) ≤
      ∑ v, (1 + d.T*d.γ^2*(degree x v+1)^2) :=
    sum_le_sum fun v _ => vertexBudget d.T (fun t => d.bid x t v) (d.votes x v)
      (u v) d.b d.γ (degree x v) (hu v).1 (hu v).2 d.hb.1 d.hb.2
      (d.votes_nn x v) (d.votes_le x v) (by simp [bid]) (fun t => d.bid_succ x t v)
  have he (v) : ∑ t ∈ range d.T, u v * (d.votes x v t - d.b) =
      d.T * max (d.meanLoad x v - d.b) 0 := by
    rw [← Finset.mul_sum,sum_sub_distrib,d.votes_total,sum_const,card_range,nsmul_eq_mul]
    unfold u
    split
    next hv => rw [max_eq_left (sub_nonneg.mpr hv)];ring
    next hv => rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hv))];ring
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum] at hh
  simp_rw [sub_mul,sum_sub_distrib,he,← Finset.mul_sum] at hh
  rw [sum_comm (s := univ) (t := range d.T)] at hh
  obtain ⟨t,ht,hm⟩ := (range d.T).exists_max_image (d.payoff x)
    ⟨0,mem_range.mpr d.hT⟩
  have hq : (∑ j ∈ range d.T, d.payoff x j) ≤ d.T*d.payoff x t := by
    simpa [nsmul_eq_mul] using sum_le_sum (s := range d.T) hm
  have hg := d.hg
  have hT := d.hT
  refine ⟨t,mem_range.mp ht,?_⟩
  rw [← sub_le_iff_le_add',regret,le_div_iff₀ (by positivity)]
  unfold payoff at hq
  unfold bill payoff
  linarith only [hh,mul_le_mul_of_nonneg_left hq hg.le]

theorem cut (x : Table V m k) :
    ∃ t < d.T, ∃ r > 0, d.bill x ≤ balance x d.b (level (d.bid x t) r) + d.regret x := by
  obtain ⟨t,ht,hu⟩ := d.round_bound x
  obtain ⟨r,hr,hv⟩ := d.payoff_cut x t
  exact ⟨t,ht,r,hr,hu.trans (add_le_add_left hv _)⟩

theorem bill_le_hall (x : Table V m k) : d.bill x ≤ hall d.b x + d.regret x := by
  obtain ⟨_,_,_,_,h⟩ := d.cut x
  exact h.trans (add_le_add_left (to_peak _ _) _)

theorem lead_size (x : Table V m k) (S : Finset V)
    (hu : d.bill x ≤ balance x d.b S + d.regret x) :
    lead d.b x ≤ (1-d.b)*S.card + d.regret x := by
  have hh : balance x 1 S ≤ hall 1 x := to_peak _ S
  rw [balance_apply] at hh hu
  unfold lead
  linarith only [hh,hu,d.hall_le_bill x]

end Market

end
end UE

