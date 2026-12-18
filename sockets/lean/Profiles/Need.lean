module
public import Profiles.Floors

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z : Type} {L : Filter Z} {w v : I → ℝ} {μ ν : Z → I → ℝ}
variable {d₀ : A → Slots T} {u : A → ℝ}

namespace Stock
variable (p : Stock d₀)

def core (n : ℕ) := Stock.of d₀ (p.copy n) (scale_pos n)

theorem core_wt (n : ℕ) (i) : (p.core n).wt i = ratio n (p.wt i) := by
  simp only [core,of,p.copy_count,ratio]

theorem core_le (n : ℕ) (i) : (p.core n).wt i ≤ p.wt i := by
  rw [core_wt];exact ratio_le _ (p.nn _)

theorem core_conv : Tendsto p.core atTop (𝓝 p) := by
  have he (i) : Tendsto (fun n => (p.core n).wt i) atTop (𝓝 (p.wt i)) := by
    simp_rw [core_wt];exact ratio_limit (p.nn _)
  apply p.tendsto he
  refine tails (fun n => (p.core n).weight) (fun _ => p.weight)
    ?_ (fun i => (he i).mul_const _) (fun _ => tendsto_const_nhds) p.weight p.weight
    tendsto_const_nhds
  intro n i
  have hp := (d₀ i).pos.le
  rw [abs_of_nonneg (mul_nonneg ((p.core n).nn _) hp)]
  exact mul_le_mul_of_nonneg_right (p.core_le n i) hp

variable [DecidableEq T]
def need (n : ℕ) (l : T) := target n (p.quota l) - loadBy (d₀ ∘ p.copy n) l

theorem quota_nn (l : T) : 0 ≤ p.quota l :=
  tsum_nonneg fun i => mul_nonneg (p.nn i) ((d₀ i).qty_range l).1

theorem quota_le (n) (l : T) : (p.core n).quota l ≤ p.quota l := by
  rw [← ((p.core n).quota_sum l).tsum_eq,← (p.quota_sum l).tsum_eq]
  exact ((p.core n).quota_sum l).summable.tsum_le_tsum (fun i =>
    mul_le_mul_of_nonneg_right (p.core_le n i) ((d₀ i).qty_range l).1)
      (p.quota_sum l).summable

theorem fits (n) (l : T) : loadBy (d₀ ∘ p.copy n) l < target n (p.quota l) := by
  have he := (p.quota_le n l).trans_lt (above n _)
  rw [core,of_quota,budget,div_lt_div_iff_of_pos_right (scale_pos _)] at he
  exact_mod_cast he

theorem need_eq (n) (l : T) :
    (p.need n l:ℝ) / scale n = budget n (p.quota l) - (p.core n).quota l := by
  rw [need,Nat.cast_sub (p.fits _ _).le,sub_div,core,of_quota]; rfl

theorem need_conv (l : T) :
    Tendsto (fun n => (p.need n l:ℝ) / scale n) atTop (𝓝 0) := by
  simp_rw [need_eq]
  simpa only [sub_self,Function.comp_def] using
    (budget_limit (p.quota_nn l)).sub ((quota_ct l).continuousAt.tendsto.comp p.core_conv)

end Stock

end
end Profiles

