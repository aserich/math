module
public import Incidence.Cycles
public import Selection.Discrete

@[expose] public section
open Real Finset Filter Topology Selection
open scoped Classical
noncomputable section
namespace Codes.Parallel
variable {n : ℕ}


def meanCycles (n : ℕ) := (Selection.Dist.uniform (Shuffle n)).E (fun e => cycles e)

theorem mean_succ (n : ℕ) : meanCycles (n+1) = meanCycles n + 1 / (n+1 : ℝ) := by
  let m := (Fintype.card (Shuffle n) : ℝ)
  let c := ∑ e : Shuffle n, (cycles e : ℝ)
  have hm : 0 < m := by unfold m; positivity
  have he (j : Fin (n+1)) :
      ∑ e : Shuffle n, ((cycles (splice e j)) : ℝ) = c + if j = 0 then m else 0 := by
    by_cases hj : j = 0 <;> simp [new_cycle,hj,sum_add_distrib,c,m]
  rw [meanCycles, ← Selection.Dist.uniform_comp Equiv.Perm.decomposeFin.symm,
      Selection.Dist.uniform_E,Fintype.sum_prod_type,meanCycles,Selection.Dist.uniform_E]
  change ((∑ j : Fin (n+1), ∑ e : Shuffle n, ((cycles (splice e j)) : ℝ)) /
    (Fintype.card (Fin (n+1) × Shuffle n) : ℝ)) = _
  simp only [he,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_prod,Fintype.card_fin,sum_ite_eq',mem_univ,ite_true]
  push_cast
  change ((n + 1) * c + m) / ((n + 1) * m) = c / m + 1 / (n+1:ℝ)
  field_simp

theorem harmonic (n : ℕ) :
    meanCycles n = ∑ i ∈ range n, 1 / ((i : ℝ)+1) := by
  induction n with
  | zero =>
    have h (e : Shuffle 0) : cycles e = 0 := by
      change Fintype.card _ = 0
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun x => by
        obtain ⟨i,rfl⟩ := (show Function.Surjective (orbit e) from Quotient.mk_surjective) x
        exact Fin.elim0 i⟩
    simp [meanCycles,h]
  | succ n ih => rw [mean_succ,ih,sum_range_succ]

theorem sublinear : Tendsto (fun n => meanCycles n / n) atTop (𝓝 0) := by
  have h0 (n) : 0 ≤ meanCycles n := by rw [harmonic]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε)))
  have hb (n) (hn : k ≤ n) : meanCycles n ≤ meanCycles k + n * (ε/2) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ i hi ih => rw [mean_succ];push_cast;linarith [hk i hi]
  have hc : Tendsto (fun n : ℕ => meanCycles k / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0,
    hc.eventually (gt_mem_nhds (half_pos hε))] with i hi hp he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (h0 _) (by positivity))]
  have hip : 0 < (i : ℝ) := by positivity
  exact (div_lt_iff₀ hip).mpr (by linarith [(div_lt_iff₀ hip).mp he, hb i hi])

end Codes.Parallel
