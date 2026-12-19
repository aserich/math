module
public import Occupy.PacketLimit
public import Mathlib.Analysis.Normed.Group.Tannery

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

theorem ord_expand_more {I : Type} (S : Finset I) (w : I → ℝ) (h : S.card ≤ M) :
    ∏ i ∈ S, (1+w i) = ∑ n ∈ range (M+1), ord n S w / n.factorial := by
  rw [ord_expand]
  refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
  intro n _ hn
  rw [mem_range] at hn
  rw [ord_last (by omega : S.card < n),zero_div]

namespace Paint

theorem ordered_nil (L : ℕ) (u : ℕ → ℝ) (j : ℕ) :
    p.ordered L u j ∅ =
      av (box p.f p.g) (fun e => ord j (isolated L e ∅) (fun R => u (spanLen R))) := by
  rw [ordered,inflation_empty,extW_empty,one_mul]
  exact av_congr fun e _ => by rw [packet,ite_eq_left (clean_empty _ _)]

theorem generating_series (L : ℕ) (u : ℕ → ℝ) :
    av (box p.f p.g) (generating L u) =
      ∑' j : ℕ, p.ordered L u j ∅ / j.factorial := by
  let N := Fintype.card (Pattern n d m k)
  have he (e : Ports n d ≃ Ports m k) : (isolated L e ∅).card ≤ N := card_le_univ _
  have hh (e : Ports n d ≃ Ports m k) :
      generating L u e =
        ∑ j ∈ range (N+1), ord j (isolated L e ∅) (fun R => u (spanLen R)) / j.factorial :=
    ord_expand_more _ _ (he e)
  rw [tsum_eq_sum (s:=range (N+1)),av_congr (fun e _ => hh e),av_sum]
  · exact sum_congr rfl fun j _ => by rw [av_div,p.ordered_nil]
  intro j hj
  rw [mem_range] at hj
  rw [p.ordered_nil]
  have hg (e : Ports n d ≃ Ports m k) :
      ord j (isolated L e ∅) (fun R => u (spanLen R)) = 0 :=
    ord_last ((he e).trans_lt (by omega)) _
  simp [hg,av]

theorem ordered_abs (L : ℕ) (u : ℕ → ℝ) (j : ℕ) :
    |p.ordered L u j ∅| ≤ (radius d k (Fintype.card C) L u)^j := by
  simpa using p.ordered_bound L u j Thin.nil (Valid.empty _ _)

end Paint

/-- Uniform in the orders of the colors at every vertex and factor. -/
theorem generating_uniform (hk : 0 < k) (w : C → ℕ) (d L : ℕ) (u : ℕ → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n, ∀ p : Paint n d m k w,
      |av (box p.f p.g) (generating L u) - exp (activity d k (Fintype.card C) L u)| < ε := by
  let I := Σ m : ℕ, Σ n : ℕ, Paint n d m k w
  let l : Filter I := comap Sigma.fst atTop
  let q := Fintype.card C
  let b := activity d k q L u
  let r := radius d k q L u
  let F : I → ℕ → ℝ := fun i j => i.2.2.ordered L u j ∅
  have hm : Tendsto (fun i : I => i.1) l atTop := tendsto_comap
  have ht (j : ℕ) : Tendsto (fun i : I => F i j) l (𝓝 (b^j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      ((packetError_limit d k q L u j 0).comp hm)
    filter_upwards [hm.eventually (eventually_ge_atTop (2*(0+2*L*(j+1))))] with i hi
    rw [Real.norm_eq_abs]
    exact i.2.2.ordered_gap hk L u j Thin.nil (Valid.empty _ _) (by simp) hi
  have hg : Tendsto (fun i : I => ∑' j : ℕ, F i j / j.factorial) l
      (𝓝 (∑' j : ℕ, b^j/j.factorial)) := by
    refine tendsto_tsum_of_dominated_convergence (f:=fun i j => F i j / j.factorial)
      (Real.summable_pow_div_factorial r) (fun j => (ht j).div_const _) ?_
    exact Eventually.of_forall fun i j => by
      rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (a:=(j.factorial:ℝ)) (by positivity)]
      exact div_le_div_of_nonneg_right (i.2.2.ordered_abs L u j) (by positivity)
  have he : exp b = ∑' j : ℕ, b^j/j.factorial := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [← he] at hg
  have ha := Metric.tendsto_nhds.mp hg ε hε
  filter_upwards [eventually_comap.mp ha] with m h n p
  rw [p.generating_series]
  exact (Real.dist_eq _ _).symm.trans_lt (h ⟨m,n,p⟩ rfl)
end
end Occupy
