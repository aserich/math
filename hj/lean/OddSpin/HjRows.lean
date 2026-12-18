module

public import OddSpin.HjNormal

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {ι J : Type} [Fintype ι] [Fintype J] {L : Type}
  [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]

lemma eval_product (μ : Measure L) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun w : ι → L => w i) (Measure.pi (fun _ => μ)) μ := by
  classical
  refine ⟨measurable_pi_apply i,?_⟩
  rw [show (fun w : ι → L => w i) = Function.eval i from rfl, Measure.pi_map_eval]
  simp

lemma select_rows (f : J → ι) (h : Function.Injective f)
    {g : L → ℝ} (hg : MeasurePreserving g μ normal) :
    MeasurePreserving (fun w : ι → L => fun i => g (w (f i)))
      (Measure.pi (fun _ => μ)) (normals J) := by
  have hi : iIndepFun (fun (i : ι) (w : ι → L) => g (w i))
      (Measure.pi (fun _ => μ)) :=
    iIndepFun_pi (X:=fun _ => g) (fun _ => hg.measurable.aemeasurable)
  have he (j : J) := (hg.comp (eval_product μ (f j))).hasLaw
  exact ⟨Measurable.of_eval (fun j => (hg.comp (eval_product μ (f j))).measurable),
    ((hi.precomp h).hasLaw_pi he).map_eq⟩

lemma energy_nn (c : ι → ℝ) : 0 ≤ energy c := Finset.sum_nonneg fun _ _ => sq_nonneg _

def standardized (i₀ : ι) (c w : ι → ℝ) : ℝ :=
  if energy c = 0 then w i₀ else dot (fun i => c i / √(energy c)) w

theorem standard_law (i₀ : ι) (c : ι → ℝ) :
    MeasurePreserving (standardized i₀ c) (normals ι) normal := by
  unfold standardized
  by_cases h : energy c = 0
  · simp only [h,↓reduceIte]
    exact eval_product normal i₀
  · have hh : energy (fun i => c i / √(energy c)) = ((1 : ℝ≥0):ℝ) := by
      rw [energy]
      simp only [div_pow,←Finset.sum_div]
      change energy c / √(energy c)^2 = _
      rw [Real.sq_sqrt (energy_nn c), div_self h,NNReal.coe_one]
    simp only [h,↓reduceIte]
    exact ⟨dot_measurable _, (dot_law _ hh).map_eq⟩

theorem destandardize (i₀ : ι) (c w : ι → ℝ) :
    √(energy c) * standardized i₀ c w = dot c w := by
  unfold standardized
  split
  next h =>
    have hv : c = 0 := by
      apply dotProduct_self_eq_zero.mp
      simpa only [dotProduct, ←sq,energy] using h
    simp [hv, dot,energy]
  next h =>
    have hp := Real.sqrt_pos.mpr (lt_of_le_of_ne (energy_nn c) (Ne.symm h))
    unfold dot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp

end
end OddSpin.HJ

