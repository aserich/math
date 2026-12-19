module
public import RowLP.Heterogeneous
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
open Matrix MeasureTheory ProbabilityTheory MultiView.Many MultiView.Many.Padding
noncomputable section
namespace RowLP.Width

theorem image_law {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
    (G : Matrix D J ℝ) :
    (stdGaussian (EuclideanSpace ℝ J)).map (toEuclideanLin G) =
      multivariateGaussian 0 (G * Gᵀ) := by
  have hp : (G * Gᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose G
  have hm := (toEuclideanLin G).continuous_of_finiteDimensional.measurable
  apply Measure.ext_of_charFun
  funext t
  let y := toEuclideanLin Gᵀ t
  have hi (x : EuclideanSpace ℝ J) :
      inner ℝ (toEuclideanLin G x) t = inner ℝ x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial,star_trivial]
    change t.ofLp ⬝ᵥ G *ᵥ x.ofLp = (Gᵀ *ᵥ t.ofLp) ⬝ᵥ x.ofLp
    rw [dotProduct_mulVec, mulVec_transpose]
  have hq : t.ofLp ⬝ᵥ (G * Gᵀ) *ᵥ t.ofLp = ‖y‖ ^ 2 := by
    rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  rw [charFun_apply,integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [hi]
  rw [← charFun_apply, charFun_stdGaussian, charFun_multivariateGaussian hp]
  simp [hq,neg_div]

variable {V D I : Type*} [Fintype V] [LinearOrder V] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] (o : D → V) {C : Matrix D D ℝ}

theorem sample_law (hc : C.PosDef) :
    (stdGaussian (EuclideanSpace ℝ (Input V I D))).map
      (fun x => WithLp.toLp 2 (fun p : I × D =>
        extract o (synth I (pad o C) *ᵥ x.ofLp) p.1 p.2)) =
      multivariateGaussian 0 (Matrix.of fun p q : I × D =>
        if p.1 = q.1 then C p.2 q.2 else 0) := by
  let G := (synth I (pad o C)).submatrix (fun p : I × D => ((o p.2,p.1),p.2)) id
  have hg : G * Gᵀ = Matrix.of (fun p q : I × D =>
      if p.1 = q.1 then C p.2 q.2 else 0) := by
    ext p q
    exact RowLP.Raw.retained_covariance o hc p.1 q.1 p.2 q.2
  rw [← hg]
  exact image_law G

theorem object_law (hc : C.PosDef) (i : I) :
    (stdGaussian (EuclideanSpace ℝ (Input V I D))).map
      (fun x => WithLp.toLp 2 (extract o (synth I (pad o C) *ᵥ x.ofLp) i)) =
      multivariateGaussian 0 C := by
  let G := (synth I (pad o C)).submatrix (fun d => ((o d,i),d)) id
  have hg : G * Gᵀ = C := by
    ext d f
    exact (RowLP.Raw.retained_covariance o hc i i d f).trans (ite_eq_left rfl)
  exact (image_law G).trans (congrArg (multivariateGaussian 0) hg)
end RowLP.Width
