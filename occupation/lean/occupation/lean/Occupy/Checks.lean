module
public import Occupy.Configuration

@[expose] public section
namespace Occupy.Statement
open Real Finset Filter Topology
open scoped Classical
noncomputable section

/-- The dual perfect-matching threshold in the degree convention of
    Cooper, Frieze, Molloy and Reed. -/
theorem exact_cover {k : ℕ} (hk : 3 ≤ k) :
    cutoff 1 (k-1) = 1 + log k / (((k:ℝ)-1) * log (k / ((k:ℝ)-1))) := by
  have hs : 0 < k-1 := by omega
  have he : 1 + (k-1) = k := by omega
  have h := critical_eq (r:=1) (by decide) hs (by omega)
  rw [he,Nat.choose_one_right] at h
  have hr : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k-1 := by linarith
  have hu : total 1 (↑(k-1:ℕ)) - log k = ((k:ℝ)-1) * log (k / ((k:ℝ)-1)) := by
    rw [total,Nat.cast_sub (by omega),Nat.cast_one,log_one,log_div (by linarith) hp.ne',
      show 1+((k:ℝ)-1)=k by ring]
    ring
  have hden : 0 < ((k:ℝ)-1) * log (k / ((k:ℝ)-1)) :=
    mul_pos hp (log_pos ((one_lt_div hp).mpr (by linarith)))
  rw [Nat.cast_one,hu] at h
  change critical 1 (k-1) = _
  apply mul_right_cancel₀ hden.ne'
  rw [h,add_mul,div_mul_cancel₀ _ hden.ne']
  linarith

/-- One complete 3-in-6 check. Cubing and taking fourth powers give
    20^3 > 2^12 and 20^4 < 2^18, with no numerical log estimates. -/
theorem three_in_six : 3 < cutoff 3 3 ∧ cutoff 3 3 < 4 := by
  have h := critical_eq (r:=3) (s:=3) (by decide) (by decide) (by decide)
  have he : total 3 3 = 6 * log 2 := by
    rw [total,show (3:ℝ)+3=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
    ring
  have h₃ := log_lt_log (show (0:ℝ) < 2^12 by norm_num) (show (2:ℝ)^12 < 20^3 by norm_num)
  have h₄ := log_lt_log (show (0:ℝ) < 20^4 by norm_num) (show (20:ℝ)^4 < 2^18 by norm_num)
  rw [log_pow,log_pow] at h₃ h₄
  norm_num [show (3+3).choose 3 = 20 by decide,he] at h h₃ h₄
  have hd : 0 < 6*log 2 - log 20 := by linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  change 3 < critical 3 3 ∧ critical 3 3 < 4
  exact ⟨lt_of_mul_lt_mul_right (by rw [h];linarith) hd.le,
    lt_of_mul_lt_mul_right (by rw [h];linarith) hd.le⟩

/-- Conditioning away the first two cycle lengths in degree two.
    Identifying the resulting incidence model with ordinary labelled
    simple graphs is a separate combinatorial argument. -/
theorem degree_two_conditioned (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s)
    (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) (hl : ∀ x y, |f x - f y| ≤ |x-y|) :
    (∀ᶠ X in large r s 2, (avoid 2 X).Nonempty) ∧
    ∃ z, Tendsto (fun L => finiteLaw 2 (r+s) 2 L (fun _ : Fin 0 → ℕ => f)) atTop (𝓝 z) ∧
      Tendsto (fun X => av (avoid 2 X) fun e => f (normalized 2 X e)) (large r s 2) (𝓝 z) := by
  let P : Params r s 2 := ⟨hr,hs,hk,le_rfl⟩
  exact ⟨many_avoid P 2, joint_limit P (by simpa using P.crit.1) 2
    (fun _ : Fin 0 → ℕ => f) (fun _ => hf) (fun _ => hl)⟩

end
end Occupy.Statement

