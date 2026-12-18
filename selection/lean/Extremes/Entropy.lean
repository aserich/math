module
public import Extremes.Gate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


theorem nats (p : Dist Bool) :
    entropy p = -(p true * log (p true) + p false * log (p false)) := by
  simp [entropy,Dist.E]

theorem uniform_entropy : entropy prior = log 2 := by
  rw [nats,fair,fair,log_div one_ne_zero (by norm_num),log_one]
  ring

theorem ent_atoms (c : Bool) : entropy (atom c) = 0 := by
  rw [nats]
  cases c <;> simp [atom_apply]

theorem neg_entropy_test : CTest (fun p : Dist Bool => -entropy p) := by
  refine ⟨entropy_ct.neg,?_⟩
  intro p q r a b ha hb he h
  have hh (i : Bool) : r i * log (r i) ≤ a * (p i * log (p i)) + b * (q i * log (q i)) := by
    have e := phi_mix (p.nn i) (q.nn i) ha hb he
    unfold phi at e
    rw [h i]
    linarith
  rw [nats,nats,nats]
  linarith [hh true, hh false]

theorem entropy_floor (p : Dist Bool) : log 2 * (1-|mag p|) ≤ entropy p := by
  have h := envelope neg_entropy_test p
  rw [uniform_entropy,ent_atoms,ent_atoms] at h
  linarith

theorem entropy_strength (μ : Trial Bool) : log 2 * (1-strength μ) ≤ av μ entropy := by
  have he := av_mono μ (continuous_const.mul (continuous_const.sub mag_ct.abs)) entropy_ct entropy_floor
  erw [av_left,av_sub _ continuous_const mag_ct.abs,(av_mean μ).const] at he
  exact he

theorem log_part (h : a ∈ Set.Icc (0:ℝ) 1) : -(a*log a) ≤ √a * (1-a) := by
  rcases h.1.eq_or_lt with he|ha
  · simp [← he]
  have hs := sqrt_pos_of_pos ha
  have hm := Real.sinh_le_self_iff.mpr (log_nonpos hs.le (sqrt_le_one.mpr h.2))
  rw [sinh_eq,exp_neg,exp_log hs,log_sqrt h.1] at hm
  have hh := mul_le_mul_of_nonneg_left hm hs.le
  rw [← mul_div_assoc,mul_sub,mul_inv_cancel₀ hs.ne',mul_self_sqrt h.1] at hh
  have hn : -(√a * log a) ≤ 1 - a := by linarith
  have hw := mul_le_mul_of_nonneg_left hn hs.le
  rwa [mul_neg,← mul_assoc,mul_self_sqrt h.1] at hw

theorem entropy_ceiling (p : Dist Bool) : entropy p ≤ 3/4 * spread p := by
  have ht := p.nn true
  have hf := p.nn false
  have he := split_mass p
  have a := log_part (a:=p true) ⟨ht,by linarith⟩
  have b := log_part (a:=p false) ⟨hf,by linarith⟩
  rw [show 1-p true = p false by linarith] at a
  rw [show 1-p false = p true by linarith] at b
  have h1 := mul_self_sqrt ht
  have h2 := mul_self_sqrt hf
  have h : √(p true)+√(p false) ≤ 3/2 := by
    nlinarith [sq_nonneg (√(p true)-√(p false))]
  have v := mul_le_mul_of_nonneg_left h (mul_nonneg (sqrt_nonneg (p true)) (sqrt_nonneg (p false)))
  rw [mul_add,mul_assoc,mul_assoc,mul_self_sqrt hf,
    mul_left_comm (√(p true)) (√(p false)) (√(p true)),
    mul_self_sqrt ht] at v
  rw [nats,spread,geometric,Real.sqrt_mul ht]
  linarith

end
end Selection.Extremes
