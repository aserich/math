import Modulus
import Sockets.ChannelAnalysis
import Sockets.Robust
open MeasureTheory ProbabilityTheory Finset Filter Real Selection Sockets
open scoped ENNReal NNReal
noncomputable section
namespace Codes.Channel
attribute [local instance] mix_unit
variable {X Y : Type} [Fintype X] [Nonempty X] [MeasurableSpace Y]
    (K : X → Measure Y) [∀ x, IsProbabilityMeasure (K x)]
theorem normalized :
    ∀ᵐ y ∂mix K, ∑ i, likelihood K y i = (Fintype.card X:ℝ) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (f:=fun y => ∑ i, likelihood K y i) (g:=fun _ => (Fintype.card X:ℝ))
    (fun s _ _ => (integrable_finsetSum _ (fun i _ => int_lik K i)).integrableOn)
    (fun s _ _ => (integrable_const _).integrableOn)
  intro s _ _
  rw [integral_finsetSum _ (fun i _ => (int_lik K i).integrableOn),
     setIntegral_const,smul_eq_mul]
  simp_rw [mass]
  simp only [Measure.real_def,mix,smul_apply,smul_eq_mul,sum_apply,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_sum (fun i _ => measure_ne_top (K i) s)]
  field_simp

open scoped Classical
def coordinates (y : Y) (i : X) :=
  if ∑ i, likelihood K y i = (Fintype.card X:ℝ)
  then likelihood K y i / (Fintype.card X:ℝ)
  else (Fintype.card X:ℝ)⁻¹

def pointLaw (y : Y) : Selection.Dist X := by
  refine ⟨coordinates K y,fun i => ?_,?_⟩
  · unfold coordinates likelihood
    split <;> positivity
  · by_cases h : ∑ i, likelihood K y i = (Fintype.card X:ℝ)
    · simp [coordinates,h,← sum_div]
    simp [coordinates,h]

omit [∀ x, IsProbabilityMeasure (K x)] in
theorem measurable_point : Measurable (pointLaw K) := by
  apply Measurable.subtype_mk
  have hm (i : X) : Measurable (fun y => likelihood K y i) :=
    (measurable_pi_apply i).comp (measurable_likelihood K)
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (measurableSet_eq_fun ((continuous_finsetSum univ (fun j _ => (show Continuous (fun u : X → ℝ => u j) from continuous_apply j))).measurable.comp (measurable_likelihood K))
    measurable_const) ((hm i).div_const _) measurable_const

def law : Trial X := ⟨(mix K).map (pointLaw K),(Measure.isProbabilityMeasure_map_iff
  (measurable_point K).aemeasurable).mpr (mix_unit K)⟩
def expand (p : Selection.Dist X) (i : X) := (Fintype.card X:ℝ)*p i
def full : Rate X := push (av (law K)) expand

omit [Nonempty X] in
theorem expand_cont : Continuous (expand (X:=X)) :=
  continuous_pi fun i => continuous_const.mul (Selection.Dist.continuous_apply i)

theorem full_eval {f : (X → ℝ) → ℝ} (hf : Continuous f) :
    full K f = ∫ y, f (likelihood K y) ∂mix K := by
  change (∫ p, (f ∘ expand) p ∂(mix K).map (pointLaw K)) = _
  rw [integral_map (measurable_point K).aemeasurable (hf.comp expand_cont).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [normalized K] with y hy
  apply congrArg f
  funext i
  change (Fintype.card X : ℝ) * coordinates K y i = _
  simp [coordinates,hy,mul_div_cancel₀ _ (show (Fintype.card X:ℝ) ≠ 0 by positivity)]

theorem full_chan : Chan (full K) (Fintype.card X) := by
  refine ⟨⟨(av_reg _).push_map expand_cont,by exact_mod_cast Fintype.card_pos (α:=X),?_⟩,?_,?_⟩
  · intro f hf hp
    rw [full_eval K hf]
    exact integral_nonneg_of_ae ((bounded K).mono fun _ hy => hp _ hy)
  · unfold Selection.mass
    rw [full_eval K continuous_const]
    simp
  intro i
  rw [full_eval K (continuous_apply i),← setIntegral_univ,mass,probReal_univ]

theorem integrable_test {f : (X → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (fun y => f (likelihood K y)) (mix K) := by
  have h : IsCompact (box X 0 (Fintype.card X)) :=
    compact_box X _ _
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.measurable.comp (measurable_likelihood K)).aestronglyMeasurable C
    ((bounded K).mono fun _ hy => hC _ hy)
end Codes.Channel
