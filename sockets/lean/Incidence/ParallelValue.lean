module
public import Incidence.Parallel

@[expose] public section
open Real Finset Filter Topology MeasureTheory Sockets Selection OnePool
noncomputable section
namespace Codes.Parallel
open Codes.BEC Codes.MET Codes.Density Codes.Density.Stability
variable {x : MET.State 3} {L : Rate Bool} {b : ℝ}


theorem blank_edge (hh : 0 < remaining fair L)
    (h : DE bitAt checkAt id (signal L) x = x) (i : Fin 3) :
    ∃ j ∈ (univ : Finset (Fin 3)).erase i, x j = pureLaw fair := by
  obtain ⟨hl,hr⟩ := erased hh h
  by_cases hi : i = 0
  · exact ⟨1,by subst i; decide,hr⟩
  exact ⟨0,mem_erase.mpr ⟨Ne.symm hi,mem_univ _⟩,hl⟩

theorem neutral (hh : 0 < remaining fair L)
    (h : DE bitAt checkAt id (signal L) x = x) (i : Fin 3) :
    out fair (broadcast checkAt x i) = pureLaw fair := by
  by_contra hn
  have hp := moment_pos hn 0
  obtain ⟨j,hj,hz⟩ := blank_edge hh h i
  rw [broadcast,check_set,incoming_moments _ (mem_univ i),
    prod_eq_zero hj (by rw [hz,moment_zero])] at hp
  exact lt_irrefl _ hp

theorem certain_penalty (I : Finset (Fin 3)) (hi : ∃ j ∈ I, x j = pureLaw fair) :
    checkBits I x = 1 := by
  obtain ⟨j,hj,hz⟩ := hi
  have hs := info_series I x (by norm_num : |(1:ℝ)| ≤ 1)
  have he (n) : (∏ i ∈ I, OnePool.moment (x i) n) = 0 :=
    prod_eq_zero hj (by rw [hz,moment_zero])
  simp only [he,mul_zero] at hs
  rw [checkBits_eq,hs.unique hasSum_zero,sub_zero,div_self (by positivity)]

theorem penalty_one (hh : 0 < remaining fair L)
    (h : DE bitAt checkAt id (signal L) x = x) :
    checkLoss univ x = 1 := by
  have hb (j) := certain_penalty _ (blank_edge hh h j)
  have hu := certain_penalty univ (x:=x) ⟨0,mem_univ _,(erased hh h).1⟩
  norm_num [checkLoss,hb,hu]

theorem root_zero (hh : 0 < remaining fair L)
    (h : DE bitAt checkAt id (signal L) x = x) :
    g bitAt checkAt id (signal L) x 0 = 1 := by
  let D := broadcast checkAt x
  have hD (j) : Chan (D j) 2 := broadcast_chan _ _ _
  have he : signal L 0 ⋆ₛ stack (keepFor bitAt D 0) = D 0 ⋆ₛ D 1 := by
    norm_num [three,signal,keepFor,bitAt]
  have hg : entropy fair = log 2 := by simp [entropy,Erasure.fair_eval]
  rw [g,outputs,he,remaining,(hD 0).tower (hD 1) _ entropy_ct,
    neutral hh h,av_pure]
  change av (out fair (broadcast checkAt x 1)) entropy / log 2 = 1
  rw [neutral hh h,av_pure,hg,div_self (by positivity)]

theorem root_one (hl : Chan L b) (hh : 0 < remaining fair L)
    (h : DE bitAt checkAt id (signal L) x = x) :
    g bitAt checkAt id (signal L) x 1 = remaining fair L / log 2 := by
  let D := broadcast checkAt x
  have hr : Chan (D 2) 2 := broadcast_chan _ _ _
  have he : signal L 1 ⋆ₛ stack (keepFor bitAt D 1) = L ⋆ₛ D 2 := by
    norm_num [three,signal,keepFor,bitAt]
  rw [g,outputs,he,remaining,same_out (hl.both hr) (hr.both hl) (hl.flip hr),
    hr.tower hl _ entropy_ct,neutral hh h,av_pure]
  rfl

theorem parallel (hl : Chan L b) (hh : 0 < remaining fair L)
    (h : DE bitAt checkAt id (signal L) x = x) :
    potential bitAt checkAt id (signal L) x = (remaining fair L / log 2) / 2 := by
  rw [MET.potential,Fin.sum_univ_two]
  simp [check_set,penalty_one hh h,root_zero hh h,root_one hl hh h]
end Codes.Parallel
