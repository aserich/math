module
public import Planting.LowerTail

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

variable {r s r' s' n m d k h : ℕ}

theorem cauchy_event (r h : ℕ) (E : Instance d k n → Prop) :
    (plantedLaw r h E)^2 ≤
      av (allowed n (d*n/k) d k h) (fun e => density r h e^2) * uniformLaw h E := by
  let S := allowed n (d*n/k) d k h
  let I := fun e => if E e then (1:ℝ) else 0
  have he (e) : I e ^2 = I e := by unfold I; split <;> norm_num
  have hu : uniformLaw h E = av S I := rfl
  have hp : plantedLaw r h E = av S (fun e => density r h e * I e) := by
    rw [planting_eq]
    exact av_congr fun e _ => by by_cases h : E e <;> simp [h,I]
  have z := av_cauchy S (density r h) I
  simp only [he] at z
  rw [hp,hu]
  exact z

theorem lower_event (r h : ℕ) (E : Instance d k n → Prop) {t : ℝ} (ht : 0 < t) :
    uniformLaw h E ≤ uniformLaw h (fun e : Instance d k n => density r h e ≤ t)
      + plantedLaw r h E / t := by
  rw [planting_eq,← av_div,uniformLaw,uniformLaw,prob,prob,← av_add]
  apply av_mono
  intro e _
  have hx := div_nonneg (density_nonneg r h e) ht.le
  split_ifs with he hg hg
  · exact le_add_of_nonneg_right hx
  · simpa only [zero_add] using (one_le_div ht).mpr (le_of_not_ge hg)
  · simp
  · simp

theorem contiguous (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    (E : ∀ n, Instance d (r+s) n → Prop) :
    Tendsto (fun n => uniformLaw h (E n)) (sizes r s d) (𝓝 0) ↔
      Tendsto (fun n => plantedLaw r h (E n)) (sizes r s d) (𝓝 0) := by
  constructor
  · intro hn
    have hu := ((second_moment P sub h).mul hn).sqrt
    rw [mul_zero,sqrt_zero] at hu
    refine squeeze_zero (fun n => ?_) (fun n => le_sqrt_of_sq_le (cauchy_event r h (E n))) hu
    rw [planting_eq]
    exact av_nonneg fun e _ => by split; exact density_nonneg _ _ _; exact le_rfl
  · intro hn
    refine rare (fun n => prob_nn _ _) fun ε hε => ?_
    obtain ⟨t,ht,he⟩ := small_density P sub h (half_pos hε)
    have hu := hn.div_const t
    rw [zero_div] at hu
    filter_upwards [he, hu.eventually (gt_mem_nhds (half_pos hε))] with n hc hx
    exact (lower_event r h (E n) ht).trans_lt ((add_lt_add hc hx).trans_le (add_halves ε).le)

end
end Occupy.Statement
