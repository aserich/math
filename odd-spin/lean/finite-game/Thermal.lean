import Solutions

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

variable {p N : ℕ} {β : ℝ}

lemma unit_cost (β : ℝ) (σ : Config N) (a : Counts.Bond Spin N p) :
    cost (signedTable p β) σ a = β * value σ a := by
  change (if a.1 then β else -β) * _ = β*(spin a.1 * _)
  cases ha : a.1 <;> simp [spin]

lemma cost_bound (hβ : 0 < β) (e : Spin) (s : Fin (p+1) → Spin) :
    |signedTable p β e s| ≤ β := by
  change |(if e then β else -β) * ∏ j, spin (s j)| ≤ β
  cases e <;> simp [abs_mul,Finset.abs_prod,abs_spin,abs_of_pos hβ]

lemma squeeze (hβ : 0 < β) (xs : List (Counts.Bond Spin N p)) (hn : 0 < N) :
    β*best xs - N*Real.log 2 ≤ pressureList (signedTable p β) xs ∧
      pressureList (signedTable p β) xs ≤ β*best xs := by
  have he (σ : Config N) :
      (xs.map (cost (signedTable p β) σ)).sum = β*total xs σ := by
    rw [show cost (signedTable p β) σ = fun a => β*value σ a from funext (unit_cost β σ),
      List.sum_map_mul_left]; rfl
  unfold pressureList
  simp_rw [he]
  constructor
  · have hh : Fintype.card (Config N) = 2^N := by
      simp [Config,Site,Spin,max_eq_left (show 1 ≤ N from hn)]
    let f := fun σ : Config N => Real.exp (β*total xs σ)
    have ht : 0 < ∑ σ, f σ := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    simp only [FiniteLaw.logMean,FiniteLaw.expMoment,one_mul,div_one,FiniteLaw.expect_uniform,hh]
    rw [Real.log_div ht.ne' (by positivity),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    obtain ⟨σ,h,hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (total xs)
    refine sub_le_sub ?_ le_rfl
    rw [best,hs]
    exact (Real.le_log_iff_exp_le ht).mpr
      (Finset.single_le_sum (f:=f) (fun _ _ => (Real.exp_pos _).le) h)
  · refine (FiniteLaw.logMean_mono _ (by norm_num)
      (g:=fun _ => β*best xs) ?_).trans (FiniteLaw.logMean_const _ one_ne_zero _).le
    exact fun σ => mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ _)) hβ.le

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
