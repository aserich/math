module
public import Cycles.Witness

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real Cycles.Frame
open scoped Classical

theorem Dist.exists_ge {Y : Type} [Fintype Y] [Nonempty Y] (d : Dist Y) (f : Y → ℝ) :
    ∃ y, d.E f ≤ f y := by
  obtain ⟨y,_,hy⟩ := exists_max_image univ f univ_nonempty
  exact ⟨y,(d.mono fun i => hy i (mem_univ _)).trans_eq (d.const _)⟩

theorem budget_step (u : ℕ → ℝ) {N : ℝ} (h : ∀ j, u j ∈ Set.Icc 0 N)
    (k m : ℕ) (hm : 0 < m) :
    ∃ j < m, u (k+k*j) - u (k*j) ≤ N/m := by
  by_contra! hs
  have hsum : ∑ _ ∈ range m, N/m < ∑ j ∈ range m, (u (k*(j+1)) - u (k*j)) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm.ne')
    intro j hj
    rw [Nat.mul_succ,add_comm (k*j)]
    exact hs j (mem_range.mp hj)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hm'.ne',
    sum_range_sub (fun j => u (k*j)),mul_zero] at hsum
  exact (not_lt_of_ge ((sub_le_self _ (h 0).1).trans (h (k*m)).2)) hsum

namespace ScanLaw

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [LinearOrder X] [OrderBot X]
  (L : ScanLaw I X) {F : Frame I} {K H : (I → X) → ℝ} {k : ℕ} {D : ℝ}

theorem energy_mono (h : ∀ y, K y ≤ H y) : L.energy K ≤ L.energy H :=
  Dist.mono _ fun _ => Dist.mono _ fun _ => h _

theorem energy_le_add {C : ℝ} (h : ∀ y, H y ≤ K y + C) :
    L.energy H ≤ L.energy K + C := by
  refine (L.energy_mono h).trans_eq ?_
  simp only [energy,Dist.add,Dist.const]

/-- Local replacement of a full ordered scan. The sum of the entropy and
the supermodular energy loses at most the displayed deterministic amount. -/
theorem approximate (hc : LocalCost F K k D) (hs : Attractive K)
    (m : ℕ) (hm : 0 < m) :
    ∃ L' : ScanLaw I X, F.Causal (k*(m-1)) L'.θ ∧
      L.value K ≤ L'.value K + (Fintype.card X : ℝ) * Fintype.card I * (1+D^2) / √(m:ℝ) := by
  obtain ⟨j,hj,hstep⟩ := budget_step (L.budget F) (L.budget_bound F) k m hm
  let l := k*j
  let t := √(m:ℝ)
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have ht2 : t^2 = (m:ℝ) := Real.sq_sqrt (by positivity)
  have he := L.one_scale l hc hs ht
  have herr : L.energy K - (L.zGrid F l).law.E (fun z => (L.rule F l z).energy K) ≤
      (Fintype.card X : ℝ) * Fintype.card I * (1+D^2) / t := by
    refine he.trans ((add_le_add (mul_le_mul_of_nonneg_left hstep ht.le) le_rfl).trans_eq ?_)
    rw [← ht2]
    field_simp
  obtain ⟨z,hz⟩ := (L.zGrid F l).law.exists_ge (fun z => (L.rule F l z).value K)
  refine ⟨L.rule F l z,Causal.mono (L.sorted_causal F l z)
    (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hj)),?_⟩
  change L.value K ≤ (L.rule F l z).value K + _ / t
  refine le_trans ?_ (add_le_add hz le_rfl)
  unfold value
  change _ ≤ (L.zGrid F l).law.E (fun z =>
    total L.g.law (L.rule F l z).ent + (L.rule F l z).energy K) + _
  rw [Dist.add]
  linarith only [L.entropy_compare F l,herr]

/-- Abstract comparison used for both applications. No premise on the sampler
or on the existence of a near-optimal local law. -/
theorem finite_comparison (hc : LocalCost F K k D) (hs : Attractive K)
    {C : ℝ} (hlo : ∀ y, K y ≤ H y) (hup : ∀ y, H y ≤ K y + C)
    (s m : ℕ) (hm : 0 < m) (hr : k*(m-1) ≤ s) :
    ∃ L : ScanLaw I X, F.Causal s L.θ ∧
      log (partition H) ≤ L.value H + (Fintype.card X:ℝ) * Fintype.card I *
        (1+D^2) / √(m:ℝ) + C := by
  obtain ⟨L',hca,he⟩ := (exactScan H).approximate hc hs m hm
  refine ⟨L',Causal.mono hca hr,?_⟩
  rw [← exact_value H]
  unfold value at *
  linarith only [he,(exactScan H).energy_le_add hup,L'.energy_mono hlo]

end ScanLaw
end
end Cycles
