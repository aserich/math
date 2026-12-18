module
public import Bethe.BimodalPhase
public import Bethe.PaperConfiguration

@[expose] public section
namespace Bethe.DegreeExamples
noncomputable section
open Bethe.GW Bethe.CM Bethe.Bimodal
open Finset Real Filter Topology MeasureTheory
open scoped ENNReal Classical

/-! Two complete applications of Theorem 8. Both start with finite
lists of degrees, prove all convergence assumptions, and use the law
of uniform perfect matchings. Here q = 3 and c = q - 1. -/

theorem hw : (0:ℝ) ≤ 43/30 := by norm_num
theorem hc : (0:ℝ) < 2 := by norm_num

/-- At stage n, the 32(n+1) vertices contribute 130(n+1) stubs. -/
abbrev mixture (n : ℕ) : Config where
  V := Fin (30*(n+1)) ⊕ Fin (2*(n+1))
  E := Fin (65*(n+1))
  nv := ⟨Sum.inr ⟨0,by omega⟩⟩
  deg := Sum.elim (fun _ => 4) (fun _ => 5)
  even := by simp [Fintype.sum_sum_type]; ring

theorem size (n : ℕ) : (mixture n).size = 32*((n:ℝ)+1) := by
  change (Fintype.card (Fin (30*(n+1)) ⊕ Fin (2*(n+1))):ℝ) = _
  simp; ring

theorem mean_value (n : ℕ) : (mixture n).average = 65/16 := by
  rw [Config.average,Config.total_eq,size]
  change 2 * (Fintype.card (Fin (65*(n+1))):ℝ) / _ = _
  rw [Fintype.card_fin]
  push_cast
  field_simp
  ring

theorem proportions (n d : ℕ) : (mixture n).freq d = CM.freq (law.activity hw) d := by
  have he : (mixture n).count d =
      (if 4 = d then 30*(n+1) else 0) + (if 5 = d then 2*(n+1) else 0) := by
    have hh : (mixture n).count d = ∑ v : (mixture n).V, if (mixture n).deg v = d then (1:ℕ) else 0 :=
      by simp [Config.count]
    rw [hh]
    change (∑ v : Fin (30*(n+1)) ⊕ Fin (2*(n+1)),
      if Sum.elim (fun _ => 4) (fun _ => 5) v = d then (1:ℕ) else 0) = _
    rw [Fintype.sum_sum_type]
    by_cases h : 4 = d <;> by_cases k : 5 = d <;> simp [h,k]
  rw [Config.freq,he,size,CM.freq,measureReal_def,← (law.clear_law hw).map_eq,
    Measure.map_apply (Data.clear_m hw) (fiber_meas d)]
  have he' : Data.clear (W:=0) hw ⁻¹' fiber d = {v | v.1 ∈ ({d}:Set ℕ)} := by ext; rfl
  rw [he',Bimodal.mass]
  by_cases a : 4 = d <;> by_cases b : 5 = d <;> simp [a,b]
  all_goals first | omega | field_simp
  all_goals norm_num

theorem sample_valid : Empirical mixture (law.activity hw) where
  grows := by
    refine tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
    rw [size]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  proportions d := by simp_rw [proportions]; exact tendsto_const_nhds
  means := by simp_rw [Data.mean_activity,Bimodal.mean,mean_value]; exact tendsto_const_nhds

/-- The example of Section 7.4 as a sequence of uniform configuration
models. In each graph 15/16 of the vertices have degree four and the
others degree five. The zero-message law is fixed, yet its value falls
strictly below the limit for the actual uniform pairings. -/
theorem realized :
    (law.activity hw).R 2 quiet = quiet.μ ∧
    ∃ ξ : GW.Law, (law.activity hw).R 2 ξ = ξ.μ ∧
      IsGreatest ((law.activity hw).levels 2) ((law.activity hw).J 2 ξ) ∧
      MatchingLimits mixture (canonical (law.activity hw)) hc ((law.activity hw).J 2 ξ) ∧
      661/100000 < (law.activity hw).J 2 ξ - (law.activity hw).J 2 quiet := by
  obtain ⟨ξ,_,hr,hm,_,_,_,_,he,hs,_⟩ := Paper.prescribed (law.activity hw) hc
  refine ⟨law.quiet_fixed hw,ξ,hr,hm,hs _ sample_valid _,?_⟩
  rw [Paper.B_eq,Data.rooted_value,← EReal.coe_add,EReal.coe_eq_coe_iff] at he
  rw [← he,law.quiet_value hw hc,Data.correction,add_sub_add_right_eq_sub]
  exact (comparison hw).2.1.trans_le (comparison hw).1

/-- A zero-field law concentrated on degree zero. -/
def silent : Data 0 where
  cap := le_rfl
  sites := Measure.dirac (entry 0)
  weights := Measure.dirac ⟨0,le_rfl,le_rfl⟩
  finite := integrable_dirac (by simp)

abbrev isolated (n : ℕ) : Config where
  V := Fin (n+1)
  E := Empty
  deg := fun _ => 0
  even := by simp

theorem silent_mean : silent.mean = 0 := by
  change (∫ s, (s.1:ℝ) ∂Measure.dirac (entry 0)) = _
  rw [integral_dirac]
  simp [entry]

theorem isolated_valid : Empirical isolated silent where
  grows := by
    refine tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
    change (n:ℝ) ≤ Fintype.card (Fin (n+1))
    simp
  proportions d := by
    have he (n : ℕ) : (isolated n).freq d = CM.freq silent d := by
      rw [CM.freq,measureReal_def]
      change _ = (Measure.dirac (entry 0) (fiber d)).toReal
      rw [Measure.dirac_apply]
      by_cases h : 0 = d
      · simp only [Config.freq, Config.count, isolated, h, filter_true, card_univ]
        simp [Config.size,Set.indicator,fiber,entry]
        exact (by positivity : (0:ℝ) < n+1).ne'
      simp [Config.freq,Config.count,isolated,fiber,entry,Set.indicator,h]
    simp_rw [he]
    exact tendsto_const_nhds
  means := by
    have he (n : ℕ) : (isolated n).average = 0 := by
      rw [Config.average,Config.total_sum]
      simp [isolated]
    simp_rw [he,silent_mean]
    exact tendsto_const_nhds

/-- The mean-zero case yields log 3, with no division by the mean. -/
theorem degenerate :
    MatchingLimits isolated (canonical silent) hc (log 3) := by
  have h := (Paper.isolated silent hc (canonical silent) silent_mean).1 isolated isolated_valid
  have he (s : Mark 0) : log (exp s.val + 2) = log 3 := by
    have hh := le_antisymm s.property.2 s.property.1
    rw [hh,exp_zero]
    norm_num
  simpa only [he,integral_const,probReal_univ,one_smul] using h

end
end Bethe.DegreeExamples
