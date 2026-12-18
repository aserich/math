module
public import Incidence.Partition
public import Incidence.InvariantBox
public import Incidence.EntropyScale

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


/-- Separate inward endpoints give a strict bracket without using a
numerical continuity modulus at zero. -/
theorem bracket : 0.4997307252 < MAP ∧ MAP < 0.4997307253 := by
  let S := {ε ∈ Pr | 0 < F ε}
  have hr : readQ rightNoise ∈ S :=
    ⟨read_mem (by decide),lt_of_lt_of_le (by norm_num) positive_value⟩
  have hl : readQ leftNoise ∈ lowerBounds S := by
    intro ε hε
    by_contra! h
    exact hε.2.not_ge ((ordered hε.1 (read_mem (by decide : leftNoise ≤ Q)) h.le).1.trans excluded)
  exact ⟨lt_of_lt_of_le (by norm_num [readQ,Q,leftNoise]) (le_csInf ⟨_,hr⟩ hl),
    lt_of_le_of_lt (csInf_le ⟨_,hl⟩ hr) (by norm_num [readQ,Q,rightNoise])⟩

theorem limits :
    F 0.4997307252 = 0 ∧ 0.00000000019 ≤ F 0.4997307253 := by
  have h₁ : (0.4997307252:ℝ) ∈ Pr := by norm_num [Pr]
  have h₂ : (0.4997307253:ℝ) ∈ Pr := by norm_num [Pr]
  refine ⟨le_antisymm ((ordered h₁ (read_mem (by decide : leftNoise ≤ Q))
    (by norm_num [readQ,Q,leftNoise])).1.trans excluded) ?_,
    positive_value.trans (ordered (read_mem (by decide : rightNoise ≤ Q)) h₂
      (by norm_num [readQ,Q,rightNoise])).1⟩
  have hn (n) : 0 ≤ actual h₁ n := by
    unfold actual MET.codeEntropy MET.givenCode
    refine mul_nonneg (div_nonneg (div_nonneg (div_nonneg ?_ (by positivity))
      (by positivity)) (by positivity)) (by positivity)
    refine sum_nonneg fun e _ => mul_nonneg ((wireLaw _ _).nn e) ?_
    unfold remaining
    exact (av_mean _).pos entropy_ct fun q _ => neg_nonneg.mpr (sum_nonpos fun j _ =>
       mul_nonpos_of_nonneg_of_nonpos (q.nn j) (Real.log_nonpos (q.nn j) (q.le j)))
  have hm := ge_of_tendsto' (show Tendsto (actual h₁) atTop (𝓝 (F 0.4997307252 / 4))
    from (formula h₁).2) hn
  linarith
end Codes.BEC.AR4JA
