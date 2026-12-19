module
public import ModuleSAT.Penalty

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

theorem inbox_near (w : Marks G F k) (h : Near μ ν a)
    {f : Rate G} (hb : 0 ≤ b) (hf : ∀ C, |f C| ≤ b) :
    |charge (inbox w μ) f - charge (inbox w ν) f| ≤ b*k^2*a := by
  rw [inbox_charge,inbox_charge,← w.sub]
  apply w.abs_bound
  intro p
  have he (U) : |∑ i, f (msg p U i)| ≤ k*b := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ b (fun _ _ => hf _)).trans_eq ?_)
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (h.iid_bound k (by positivity) he).trans_eq (by ring)

theorem update_near (w : Marks G F k) (ht : 0 ≤ t) (h : Near μ ν a) :
    Near (update w t 0 μ) (update w t 0 ν) (2*t*k^2*a) := by
  refine ⟨mul_nonneg (by positivity) h.nn,?_⟩
  intro b hb f hf
  obtain ⟨s,_,he⟩ := site_mean (rates_nn w ht le_rfl ν) (rates_nn w ht le_rfl μ) f
  let ξ := site (path (t • inbox w ν) (t • inbox w μ) s)
  have hh (C) : |effect ξ f C| ≤ 2*b :=
    ξ.abs_bound fun i => (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (two_mul _).symm)
  rw [update,update,he,abs_neg,charge_diff,rates,rates,zero_add,zero_add,
    charge_scale,charge_scale,← mul_sub,abs_mul,abs_of_nonneg ht]
  have hz := mul_le_mul_of_nonneg_left (inbox_near w h (by positivity) hh) ht
  refine le_trans hz ?_
  exact le_of_eq (by ring)

def energySlope (G F : Type) [Finite G] [Finite F] (k : ℕ) (t : ℝ) :=
  log (Nat.card G) * (2*t*k^2) + t * log (Nat.card F) * (k+1:ℝ)^2

theorem score_near (w : Marks G F k) (ht : 0 ≤ t) (h : Near μ ν a) :
    |score w t 0 μ - score w t 0 ν| ≤ energySlope G F k t * a := by
  rw [score,score,add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg ht]
  have hu := local_tame.close (update_near w ht h)
  have hv := ((react_tame w).sub (gain_tame w)).close h
  exact (add_le_add hu (mul_le_mul_of_nonneg_left hv ht)).trans_eq (by unfold energySlope;ring)

def slopeCost (G F : Type) [Finite G] [Finite F] (k : ℕ) (t : ℝ) :=
  energySlope G F k t + exp (t*k) * ((2*t*k^2+1)/2) * log (Nat.card G)

theorem slopeCost_nn (G F : Type) [AddCommGroup G] [Finite G] [AddCommGroup F] [Finite F]
    (k : ℕ) (ht : 0 ≤ t) : 0 ≤ slopeCost G F k t := by
  have := group_nn G
  have := group_nn F
  unfold slopeCost energySlope
  positivity

theorem penalty_close (w : Marks G F k) (ht : 0 ≤ t) (h : Near μ ν a) :
    |penalized w t μ - penalized w t ν| ≤ slopeCost G F k t * a := by
  rw [penalized,penalized,sub_sub_sub_comm,← sub_mul,pinShare,pinShare,
    ← mul_sub,← sub_div]
  refine (abs_sub _ _).trans (le_trans (b := energySlope G F k t * a +
    exp (t*k) * ((2*t*k^2*a+a)/2) * log (Nat.card G)) (add_le_add (score_near w ht h) ?_) ?_)
  · rw [abs_mul,abs_mul,abs_div,abs_of_nonneg (Real.exp_pos _).le,abs_of_nonneg (group_nn G),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (variation_diff.trans (add_le_add (update_near w ht h).variation_le h.variation_le))
      (by norm_num)) (Real.exp_pos _).le) (group_nn G)
  unfold slopeCost
  exact le_of_eq (by ring)

end
end ModuleSAT

