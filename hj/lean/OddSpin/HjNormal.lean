module

public import OddSpin.HjGap

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

/-! A row of independent Gaussian coordinates. -/
variable {ι : Type} [Fintype ι]

def normals (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι => normal)
instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (normals ι) := by
  unfold normals; infer_instance

def dot (c w : ι → ℝ) : ℝ := ∑ i, c i * w i
def energy (c : ι → ℝ) : ℝ := ∑ i, c i ^ 2

lemma dot_measurable (c : ι → ℝ) : Measurable (dot c) := by
  unfold dot; fun_prop

theorem dot_law (c : ι → ℝ) {v : ℝ≥0} (h : energy c = v) :
    HasLaw (dot c) (gaussianReal 0 v) (normals ι) := by
  refine ⟨(dot_measurable _).aemeasurable, Measure.ext_of_charFun ?_⟩
  ext t : 1
  rw [charFun_gaussianReal, charFun_apply_real, integral_map
    (dot_measurable c).aemeasurable (by fun_prop)]
  let f (i : ι) (x : ℝ) := Complex.exp (((t*c i:ℝ):ℂ)*x*Complex.I)
  have he (w : ι → ℝ) : Complex.exp ((t:ℂ)*dot c w*Complex.I) = ∏ i, f i (w i) := by
    unfold dot f
    rw [← Complex.exp_sum, Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp_rw [he]
  unfold normals
  rw [integral_fintype_prod_eq_prod f]
  have hi (i : ι) : (∫ x, f i x ∂normal) =
      Complex.exp (-((t:ℂ)*c i)^2/2) := by
    unfold f normal
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    push_cast;ring
  simp_rw [hi]
  rw [← Complex.exp_sum, ←h,energy, Complex.ofReal_sum]
  push_cast
  simp only [mul_zero,zero_mul,zero_sub,Finset.sum_mul,← Finset.sum_neg_distrib,
    ←Finset.sum_div,←neg_div]
  congr 1
  ring_nf

end
end OddSpin.HJ

