module

public import MultiView.MatrixBounds
public import MultiView.ManyTails

@[expose] public section

/-!
A Gaussian model in terms of the elementary pair-score matrices.
The single-observation identities are deterministic matrix equalities.
The theorem derives all simultaneous, dependent exponential bounds.
-/

namespace MultiView.Many
open MultiView.Gaussian Matrix Real MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {V I J K : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    [DecidableEq K]

/-- Row-pair operators in the space of the observed coordinates, before
pullback by the covariance factor G. The four exact identities are separated
from the quantitative smallness conditions in the theorem. -/
structure Frame (G : Matrix J K ℝ) (N : Item V I → Matrix J J ℝ)
    (S : EuclideanSpace ℝ K → Tables V I) (A : Edge V → ℝ) : Prop where
  sym : ∀ p, (N p)ᵀ = N p
  gram : ∀ p q, (N p * N q).trace = if p = q then A p.1 / 2 else 0
  centered : ∀ p, (Gᵀ * N p * G).trace = center A p
  observed : ∀ x p, S x p = quad (Gᵀ * N p * G) x

variable {G : Matrix J K ℝ} {N : Item V I → Matrix J J ℝ}
    {S : EuclideanSpace ℝ K → Tables V I} {A : Edge V → ℝ}

/-- Combine the elementary matrices using fixed slopes. -/
def combine (N : Item V I → Matrix J J ℝ) (a : Item V I → ℝ) :=
  ∑ p, a p • N p

def varianceCost (a : Item V I → ℝ) (A : Edge V → ℝ) :=
  ∑ p, a p ^ 2 * A p.1

omit [DecidableEq K] in
theorem Frame.combine_sym (h : Frame G N S A) (a : Item V I → ℝ) :
    (combine N a)ᵀ = combine N a := by
  simp only [combine, transpose_sum, transpose_smul, h.sym]

omit [DecidableEq K] in
theorem Frame.combine_energy (h : Frame G N S A) (a : Item V I → ℝ) :
    frob (combine N a) = varianceCost a A / 2 := by
  rw [← trace_frob (h.combine_sym a)]
  simp only [combine, Matrix.sum_mul, Matrix.mul_sum, trace_sum, Matrix.smul_mul,
    Matrix.mul_smul, trace_smul, smul_eq_mul, h.gram]
  unfold varianceCost
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro p _
  simp [mul_ite]
  ring

omit [DecidableEq K] in
theorem Frame.test_quad (h : Frame G N S A) (a : Item V I → ℝ)
    (x : EuclideanSpace ℝ K) :
    testValue (S x) A a = quad (Gᵀ * combine N a * G) x -
      (Gᵀ * combine N a * G).trace - varianceCost a A / 2 := by
  simp only [combine, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_sum, trace_smul, h.centered, smul_eq_mul, testValue, affine, piece, h.observed,
    quad, Matrix.sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, varianceCost,
    Finset.sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq I] in
theorem combine_small {ρ : ℝ}
    (small : ∀ p (y : J → ℝ), |y ⬝ᵥ (N p *ᵥ y)| ≤ ρ * (y ⬝ᵥ y))
    (a : Item V I → ℝ) (ha : ∀ p, |a p| ≤ 1)
    {T : Finset (Item V I)} (hs : ∀ p, p ∉ T → a p = 0)
    (y : J → ℝ) :
    |y ⬝ᵥ (combine N a *ᵥ y)| ≤ (T.card : ℝ) * ρ * (y ⬝ᵥ y) := by
  classical
  have he : combine N a = ∑ p ∈ T, a p • N p := by
    symm
    exact sum_subset (subset_univ T) fun p _ hp => by simp [hs p hp]
  rw [he, Matrix.sum_mulVec, dotProduct_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ T, ρ * (y ⬝ᵥ y) := by
      apply sum_le_sum
      intro p _
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha p)).trans (small p y)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]


/-- A sufficient condition for the entire family of affine tests, with the
same tilt for every subset and every maximizing choice of slopes. -/
theorem Frame.moments (h : Frame G N S A) {M : ℕ} {ρ η t : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (ht : 0 ≤ t)
    (rate : t*(1+η)^3 ≤ 1)
    (cov : Upper G (1+η))
    (small : ∀ p (y : J → ℝ), |y ⬝ᵥ (N p *ᵥ y)| ≤ ρ * (y ⬝ᵥ y))
    (radius : 2 * t * ((Fintype.card (Edge V):ℝ)*(M:ℝ)^2) * ρ * (1+η) ≤ η / 4) :
    Moments (stdGaussian (EuclideanSpace ℝ K)) S A t M := by
  intro U hU a ha hs
  let T := itemsIn V U
  let F := Gᵀ * combine N a * G
  have sym : Fᵀ = F := sym_change _ (h.combine_sym a)
  have herm : F.IsHermitian := isHermitian_iff_isSymm.mpr sym
  have bound (x : K → ℝ) : |x ⬝ᵥ (F *ᵥ x)| ≤
      ((T.card:ℝ) * ρ * (1+η)) * (x ⬝ᵥ x) := by
    unfold F
    rw [quad_change]
    refine (combine_small small a ha hs (G *ᵥ x)).trans ?_
    rw [mul_assoc ((T.card:ℝ) * ρ)]
    exact mul_le_mul_of_nonneg_left (cov x) (by positivity)
  have hc : (T.card : ℝ) ≤ (Fintype.card (Edge V):ℝ)*(M:ℝ)^2 := by
    have hc' : T.card = Fintype.card (Edge V)*U.card^2 := by simp [T, itemsIn, pow_two]
    exact_mod_cast hc'.le.trans (Nat.mul_le_mul_left (Fintype.card (Edge V)) (Nat.pow_le_pow_left hU 2))
  have eig (i : K) : |2 * (t * herm.eigenvalues i)| ≤ η/4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have he := eigen_bound herm bound i
    refine le_trans ?_ radius
    rw [show 2*t*((Fintype.card (Edge V):ℝ)*(M:ℝ)^2)*ρ*(1+η) = 2*(t*(((Fintype.card (Edge V):ℝ)*(M:ℝ)^2)*ρ*(1+η))) by ring]
    gcongr
    exact he.trans (by gcongr)
  have en : (1+η)*t^2*(F*F).trace ≤ t * varianceCost a A / 2 := by
    rw [trace_frob sym]
    have hf := cov.frob_both (by positivity) (combine N a)
    refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (1+η)*t^2)).trans ?_
    have hc' := mul_le_mul_of_nonneg_left rate
      (mul_nonneg ht (frob_nonneg (combine N a)))
    rw [h.combine_energy] at hc' ⊢
    linarith only [hc']
  simp_rw [h.test_quad]
  exact quadratic_moment herm hη1 eig en

theorem tilt_rate {ε : ℝ} (he : 0 < ε) :
    (1-ε/16)*(1+ε/128)^3 ≤ 1 := by
  have h1 := sq_nonneg ε
  have h2 := pow_nonneg he.le 3
  have h3 := pow_nonneg he.le 4
  linarith only [he, h1, h2, h3]

end
end MultiView.Many
