module
public import Bethe.ZeroMean

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

variable {W c : ℝ} {D : Data W} (K : Fields D)

/-- The marked root law for a degree distribution of mean zero. -/
def isolated : Tree where
  V := Mark W
  μ := K.kernel 0
  ports _ := ∅
  move v _ := v
  back _ i := i
  b v := v.val
  w _ _ := 0
  mp := measurable_const
  mm _ := measurable_id
  mr _ := measurable_const
  mb := measurable_subtype_coe
  mw _ := measurable_const
  hb v := v.property.1
  hw _ _ := le_rfl
  incidence := by simp
  reverse _ _ _ := rfl
  twice _ _ _ := rfl
  same _ _ _ := rfl
  balance := by simp

theorem isolated_bounded : (isolated K).Bounded W :=
  ⟨D.cap,fun v => v.property.2,fun _ _ => D.cap⟩

theorem isolated_finite : (isolated K).FiniteMean := by
  change Integrable (fun v => ((isolated K).degree v : ℝ)) (isolated K).μ
  have he (v) : (isolated K).degree v = 0 := rfl
  simp_rw [he,Nat.cast_zero]
  exact integrable_const _

theorem isolated_bethe (hc : 0 < c) : (isolated K).bethe c = emptyValue K c 0 := by
  obtain ⟨x,hx⟩ := Tree.greatest_exists hc (isolated_bounded K)
  rw [Tree.bethe_eq hc (isolated_bounded K),← hx.1.value hc (isolated_bounded K) (isolated_finite K)]
  have he := hx.1.stationary hc (isolated_bounded K) (isolated_finite K)
  apply integral_congr_ae
  filter_upwards [he] with v hv
  have he' : x v = spin c ((isolated K).b v) := by
    simpa [Tree.localTotal,show (isolated K).ports v = ∅ from rfl] using hv
  simp only [Tree.utility,Tree.vertex,Tree.star,show (isolated K).ports v = ∅ from rfl,
    sum_empty,zero_div,add_zero,he']
  exact (site_spin hc ((isolated K).b v)).symm

theorem isolated_sequence {G : ℕ → Graph} {M : ∀ n, Model (G n)}
    (h : TreeSequence M (isolated K) c W) (hi : Tree.UI (fun n => (M n).unroll)) :
    Tendsto (fun n => (M n).original) atTop (𝓝 (emptyValue K c 0)) := by
  have he := h.original_limit (isolated_finite K)
    (h.converges.mean_limit (isolated_finite K) (fun n => (M n).unroll_finite) hi)
  have hz : (isolated K).bill logWeight = fun _ => 0 :=
    funext fun v => by rw [Tree.bill,Tree.star,show (isolated K).ports v = ∅ from rfl,sum_empty]
  rwa [isolated_bethe K h.positive,hz,integral_zero,zero_div,add_zero] at he

end
end Bethe.CM
