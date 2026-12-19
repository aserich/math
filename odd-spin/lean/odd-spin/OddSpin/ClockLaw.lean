module
public import OddSpin.Clock

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Clock
noncomputable section
open Replica Heat

/-! # Area and total-variation bounds for the transported distribution -/

def reindex (W : Warp) (y : ℝ → ℝ) := fun t => y (W.s.symm t)
lemma compose {y : ℝ → ℝ} (W : Warp) (h : Profile y) :
    Profile (reindex W y) :=
  ⟨h.meas.comp W.inv.continuous.measurable,fun _ => h.range _⟩

lemma monotone {y : ℝ → ℝ} (W : Warp) (h : CDF y) :
    CDF (reindex W y) := ⟨compose W h.toProfile,h.mono.comp W.s.symm.monotone⟩

variable (E : Set ℝ) {f g : ℝ → ℝ} {h c : ℝ}

lemma bias_dist (hf : Integrable f unit) (hg : Integrable g unit) :
    |bias E f - bias E g| ≤ 2*diff f g := by
  have hu : |(∫ t, f t ∂unit) - ∫ t, g t ∂unit| ≤ diff f g := by
    rw [← integral_sub hf hg]
    exact abs_integral_le_integral_abs
  have he : |(∫ t in E, f t ∂unit) - ∫ t in E, g t ∂unit| ≤ diff f g := by
    rw [← integral_sub hf.integrableOn hg.integrableOn]
    exact abs_integral_le_integral_abs.trans (setIntegral_le_integral
      (hf.sub hg).abs (Eventually.of_forall fun _ => abs_nonneg _))
  unfold bias
  have h' := mul_le_mul_of_nonneg_left hu (mass_nn E)
  have hi := h'.trans (mul_le_of_le_one_left (diff_nonneg _ _) (mass_le E))
  rw [← abs_of_nonneg (mass_nn E),← abs_mul,abs_le] at hi
  rw [abs_le] at he ⊢
  constructor <;> linarith

lemma flag_bias (x : ℝ → ℝ) (t : ℝ) : |bias E (fun z => flag (x z) t)| ≤ mass E := by
  let F := fun z => flag (x z) t
  have hn (ν : Measure ℝ) : 0 ≤ ∫ z, F z ∂ν := integral_nonneg fun _ => on_nonneg _ _
  have hu : (∫ z, F z ∂unit) ≤ 1 :=
    (le_abs_self _).trans (avg_bdd fun _ => on_bd _ _)
  have he : (∫ z in E, F z ∂unit) ≤ mass E := by
    have hb := norm_integral_le_of_norm_le_const (C:=1) (f:=F) (μ:=unit.restrict E)
      (Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (on_bd _ _))
    rw [Real.norm_eq_abs,measureReal_restrict_apply_univ,one_mul] at hb
    exact (le_abs_self _).trans hb
  rw [bias,abs_le]
  change -mass E ≤ mass E*(∫ z, F z ∂unit) - (∫ z in E, F z ∂unit) ∧
    mass E*(∫ z, F z ∂unit) - (∫ z in E, F z ∂unit) ≤ mass E
  constructor <;> nlinarith [mass_nn E,hn unit,hn (unit.restrict E)]

lemma law_move (hh : h ∈ Ioo (0:ℝ) (1/2)) (hy : Profile f) (k : ℕ) (c t : ℝ) :
    |law k c (reindex (move E h) f) t - law k c f t| ≤ h*mass E := by
  have hi := (on_anti t).measurable.comp (hy.lev k c)
  have eq := change E hh hi (on_int (hy.lev k c) t)
  simp only [Function.comp_apply] at eq
  have he : law k c (reindex (move E h) f) t =
      law k c f t + h*bias E (fun z => flag (levels k c f z) t) := eq
  rw [he,add_sub_cancel_left,abs_mul,abs_of_nonneg hh.1.le]
  exact mul_le_mul_of_nonneg_left (flag_bias E _ _) hh.1.le

lemma change_size (hh : h ∈ Ioo (0:ℝ) (1/2)) (hy : Profile f) (k : ℕ) (hc : 0 ≤ c) :
    dist₁ 0 c (law k c (reindex (move E h) f)) (law k c f) ≤ c*(h*mass E) := by
  have hi := ((compose (move E h) hy).law k c).gap (hy.law k c).toProfile 0 c
  have he := intervalIntegral.integral_mono_on hc hi
    (intervalIntegrable_const (c:=h*mass E)) (fun t _ => law_move E hh hy k c t)
  simpa only [dist₁,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using he


end
end OddSpin.Clock

