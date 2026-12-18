module
public import Bethe.Occurrence

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

/-- The convergence hypotheses on the input degree sequence in Theorem 8. -/
structure Empirical (C : ℕ → Config) {W : ℝ} (D : Data W) : Prop where
  grows : Tendsto (fun n => (C n).size) atTop atTop
  proportions : ∀ d, Tendsto (fun n => (C n).freq d) atTop (𝓝 (freq D d))
  means : Tendsto (fun n => (C n).average) atTop (𝓝 D.mean)

namespace Empirical
variable {C : ℕ → Config} {W : ℝ} {D : Data W} (h : Empirical C D)
include h

theorem subseq {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) : Empirical (fun n => C (a n)) D :=
  ⟨h.grows.comp ha,fun d => (h.proportions d).comp ha,h.means.comp ha⟩

theorem spare (d k : ℕ) :
    Tendsto (fun n => Pattern.spare (C n) d k) atTop (𝓝 (freq D d)) := by
  have he := (h.proportions d).sub ((tendsto_const_nhds (x:=(k:ℝ))).div_atTop h.grows)
  rw [sub_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le he (h.proportions d) (fun n => ?_) (fun n => ?_)
  · unfold Config.freq Pattern.spare
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (C n).size_pos.le
    by_cases hk : k ≤ (C n).count d
    · exact (Nat.cast_sub hk).ge
    exact (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hk))).trans (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (C n).size_pos.le

variable [D.Positive]

theorem many : ∀ᶠ n in atTop, 0 < (C n).total := by
  filter_upwards [h.means.eventually (lt_mem_nhds D.positive)] with n hn
  simpa only [zero_mul] using (lt_div_iff₀ (C n).size_pos).mp hn

theorem budget {r : ℕ} (A : Pattern r) (K : Fields D) (P : Paint) :
    Tendsto (fun n => A.budget K P (C n)) atTop (𝓝 (A.chance K P)) :=
  ((tendsto_finsetProd univ fun v _ => h.spare (A.deg v) (Fintype.card A.Node)).mul
    ((h.means.inv₀ D.positive.ne').pow _)).mul_const _

end Empirical
end
end Bethe.CM
