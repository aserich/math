module
public import Bethe.ResponseOrder

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {X : ℝ → T.V → ℝ} {u p : T.V → ℕ → ℝ}


def susceptibility (T : Tree) (c : ℝ) (x : T.V → ℝ) (u : T.V → ℕ → ℝ) (v : T.V) :=
  ⨆ r : ℕ, ENNReal.ofReal (x v * (1-x v) * T.susceptibilityFull c u r v)

def quotient (X : ℝ → T.V → ℝ) (x : T.V → ℝ) (t : ℝ) (n : ℕ) (v : T.V) :=
  (X (t+bias n) v - x v) / bias n

theorem dspin_eq (hc : 0 < c) (a : ℝ) :
    dspin c a = spin c a * (1-spin c a) := by
  rw [dspin,spin]; field_simp; ring

variable (h : T.BranchOf c X) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (ht : 0 < t) (hx : T.On c t x)
include h hc hW hf ht hx

theorem BranchOf.quot_mean (n : ℕ) :
    (∫⁻ v, ENNReal.ofReal (quotient X x t n v) ∂T.μ) =
      ENNReal.ofReal ((T.rootMean (X (t+bias n)) - T.rootMean x)/bias n) := by
  have hy := h _ (add_pos ht (bias_pos n)).le
  have hi := hy.trial.integrable hc
  have hj := hx.trial.integrable hc
  have hh : 0 ≤ᵐ[T.μ] quotient X x t n := by
    filter_upwards [hx.sorted hy hc hW hf ht.le (lt_add_of_pos_right _ (bias_pos n))] with v hv
    exact div_nonneg (sub_nonneg.mpr hv) (bias_pos n).le
  have hk : Integrable (quotient X x t n) T.μ := (hi.sub hj).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hk hh]
  unfold quotient
  rw [integral_div,integral_sub hi hj];rfl


theorem BranchOf.finite_response (r : ℕ) :
    ∀ᵐ v ∂T.μ, ENNReal.ofReal (x v * (1-x v) * T.susceptibilityFull c (T.msg c x) r v) ≤
      liminf (fun n => ENNReal.ofReal (quotient X x t n v)) atTop := by
  have he (n) := hx.increase (h _ (add_pos ht (bias_pos n)).le) hc hW hf ht.le (bias_pos n) r
  filter_upwards [ae_all_iff.mpr he,(hx.solves hc hW hf ht.le).2] with v hv hu
  have hs := response_limit hc (fun v => T.b v+t) (T.msg c x) r v
  rw [dspin_eq hc,← hu] at hs
  rw [← (ENNReal.tendsto_ofReal hs).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (sub_le_sub (hv n) le_rfl) (bias_pos n).le))

theorem BranchOf.integral_response (hd : HasDerivAt (T.magnet X) L t) :
    (∫⁻ v, T.susceptibility c x (T.msg c x) v ∂T.μ) ≤ ENNReal.ofReal L := by
  let f (n : ℕ) (v : T.V) := ENNReal.ofReal (quotient X x t n v)
  have hm (n) : Measurable (f n) :=
    (((h _ (add_pos ht (bias_pos n)).le).trial.meas.sub hx.trial.meas).div_const _).ennreal_ofReal
  have hl : Tendsto (fun n => ∫⁻ v, f n v ∂T.μ) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.tendsto_ofReal (h.quotients hc hW ht hd hx)).congr'
      (Eventually.of_forall fun n => (h.quot_mean hc hW hf ht hx n).symm)
  refine le_trans ?_ ((lintegral_liminf_le hm).trans_eq hl.liminf_eq)
  exact lintegral_mono_ae ((ae_all_iff.mpr (h.finite_response hc hW hf ht hx)).mono
    fun _ hv => iSup_le hv)

end
end Bethe.Tree
