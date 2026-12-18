module
public import Bethe.OriginalBounds
public import Bethe.SampleTests

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

namespace Config
variable (C : Config) {W c : ℝ} {D : Data W} (K : Fields D) (hc : 0 < c)

def cap (c W : ℝ) := W + log (1+c) + C.average * W / 2

theorem tariff (W : ℝ) : Fintype.card C.E * W / C.size = C.average * W / 2 := by
  rw [average,C.total_eq]
  ring

theorem bound (ω : C.Sample W) : C.observable hc ω ∈ Set.Icc (0:ℝ) (C.cap c W) := by
  rw [cap,← C.tariff]
  exact (C.model hc ω).original_range (C.bounded hc ω)

theorem obs_int : Integrable (C.observable hc) (C.law K) :=
  int_bound (C.obs_meas hc) fun ω => (abs_of_nonneg (C.bound hc ω).1).trans_le (C.bound hc ω).2

theorem error_int (a : ℝ) :
    Integrable (fun ω => |C.observable hc ω - a|) (C.law K) :=
  ((C.obs_int K hc).sub (integrable_const a)).abs

end Config

variable (C : ℕ → Config) {W c : ℝ} {D : Data W} (K : Fields D) (hc : 0 < c) (a : ℝ)

/-- The probability spaces themselves vary with the graph size. -/
def InMean :=
  Tendsto (fun n => ∫ ω, |(C n).observable hc ω - a| ∂(C n).law K) atTop (𝓝 0)

def InProbability :=
  ∀ ε > (0:ℝ), Tendsto (fun n => ((C n).law K).real
    {ω | ε ≤ |(C n).observable hc ω - a|}) atTop (𝓝 0)

variable {C K hc a}

theorem InMean.prob (h : InMean C K hc a) : InProbability C K hc a := by
  intro ε hε
  unfold InMean at h
  have he := h.div_const ε
  rw [zero_div] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => measureReal_nonneg) (fun n => ?_)
  rw [le_div_iff₀ hε,mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((C n).error_int K hc a) ε

namespace Empirical
variable (h : Empirical C D) (K : Fields D) (hc : 0 < c)
include h

theorem bounded_errors (a : ℝ) : ∃ L > (0:ℝ),
    ∀ᶠ n in atTop, ∀ ω : (C n).Sample W, |(C n).observable hc ω-a| ≤ L := by
  let B := W + log (1+c) + D.mean*W/2
  have ht : Tendsto (fun n => (C n).cap c W) atTop (𝓝 B) :=
    ((h.means.mul_const W).div_const 2).const_add _
  refine ⟨|B| + 1 + |a|,by positivity,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (show B < |B|+1 by linarith [le_abs_self B]))]
    with n hn
  intro ω
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_of_nonneg ((C n).bound hc ω).1]
  exact ((C n).bound hc ω).2.trans hn.le

variable [D.Positive]

theorem limit_mean : InMean C K hc (D.limitTree.bethe c + D.correction) := by
  let b := D.limitTree.bethe c + D.correction
  obtain ⟨L,hL,hb⟩ := h.bounded_errors hc b
  refine transfer (fun n => (C n).law K) (fun i n => (C n).error D hc i)
    (fun n ω => |(C n).observable hc ω - b|) (fun i n =>
      unit_int ((C n).error_meas D hc i) ((C n).error_range D hc i))
    (fun i n x => ((C n).error_range D hc i x).1) (h.test_means K hc)
    (fun n => continuous_abs.measurable.comp (((C n).obs_meas hc).sub_const b)) (fun _ _ => abs_nonneg _) hL hb ?_
  intro a ha x hx
  have hs := local_of_tests (C:=fun n => C (a n)) (D:=D) hc x hx
  have ht := hs.gw (((h.subseq ha).means).congr' (Eventually.of_forall fun n =>
    ((x n).1.mean ((C (a n)).model hc (x n))).symm))
  simpa only [Config.observable,b,sub_self,abs_zero] using (ht.sub_const b).abs

end Empirical
end
end Bethe.CM
