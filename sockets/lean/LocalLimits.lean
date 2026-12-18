import Tests
import Coding
open Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel
noncomputable section
namespace Codes.Coding
variable {Y : Type} [MeasurableSpace Y]
variable {d m k : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
    (W : Fin d → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (W i x)]

theorem all_sites {ε : ℝ} (he : 0 < ε) {f : Bias → ℝ} (hf : Continuous f) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ i, ∀ D : Rate Bool, Chan D (2^k) →
      |av (out fair (coarse W n i ⋆ₛ D)) f -
       av (out fair (exactChannel W i ⋆ₛ D)) f| ≤ ε := by
  apply eventually_all.mpr
  intro i
  exact posterior_test (W i) (one_le_pow₀ (by norm_num)) fair hf he

theorem step_test (j : Fin k) {f : Bias → ℝ} (hf : Continuous f) :
    TendstoUniformly
      (fun n x => av ((design v w (coarse W n)).step 1 (common k x) j) f)
      (fun x => av ((design v w (exactChannel W)).step 1 (common k x) j) f) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [all_sites W (half_pos he) hf k] with n hn
  intro x
  rw [dist_comm,Real.dist_eq,Profile.step,Profile.step,lawSum_av _ _ _ hf,lawSum_av _ _ _ hf]
  let P := design v w (coarse W n)
  change |((routes P.tag j).E _) - ((routes P.tag j).E _)| < _
  rw [← Selection.Dist.sub]
  refine lt_of_le_of_lt ((routes P.tag j).abs_bound (c:=ε/2) ?_) (half_lt_self he)
  intro i
  have hh := keep_chan v (by norm_num : (1:ℝ) ≤ 2)
    ((finite_good v w W n).feeds ⟨zero_le_one,le_rfl⟩ (common k x)) (v i)
  exact hn (v i) _ (stack_chan (by norm_num : (1:ℝ) ≤ 2)
    (omit_chan (by norm_num : (1:ℝ) ≤ 2) hh i))

variable [NeZero d]
theorem value_uniform :
    TendstoUniformly
      (fun n => functional (design v w (coarse W n)))
      (functional (design v w (exactChannel W))) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [all_sites W (half_pos he) entropy_ct k] with n hn
  intro x
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [dist_comm,Real.dist_eq,functional,functional,← sub_div,abs_div,abs_of_pos hd]
  dsimp only [design]
  rw [add_sub_add_right_eq_sub,← sum_sub_distrib]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply (div_le_iff₀ hd).mpr
  apply (abs_sum_le_sum_abs _ _).trans
  have heq : ε/2*d = ∑ _ : Fin d, ε/2 := by simp [mul_comm]
  rw [heq]
  apply sum_le_sum
  intro i _
  exact hn i _ (stack_chan (by norm_num : (1:ℝ) ≤ 2)
    (keep_chan v (by norm_num) ((finite_good v w W n).feeds
      ⟨zero_le_one,le_rfl⟩ (common k x)) i))
end Codes.Coding
