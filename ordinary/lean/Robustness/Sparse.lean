module
public import Robustness.Sandwich

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Local linear statistics on the original pair-score table. -/
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J]
    {G : Matrix (Coord V I D) J ℝ} {R : Edge V → Matrix D D ℝ}
    {ρ η t h a b c L : ℝ} {u : Item V I → ℝ}

def statistic (S : Tables V I) (A : Edge V → ℝ) (u : Item V I → ℝ) :=
  ∑ p, u p * (S p - center A p)

theorem statistic_add (S : Tables V I) (A : Edge V → ℝ) (u v : Item V I → ℝ) :
    statistic S A (u+v) = statistic S A u + statistic S A v := by
  simp only [statistic,Pi.add_apply,add_mul,sum_add_distrib]

def energies (R : Edge V → Matrix D D ℝ) : Edge V → ℝ := fun e => frob (R e)

def sample (G : Matrix (Coord V I D) J ℝ) (R : Edge V → Matrix D D ℝ)
    (u : Item V I → ℝ) (b : ℝ) (x : EuclideanSpace ℝ J) :=
  b * statistic (observed G R x) (energies R) u

omit [DecidableEq J] [DecidableEq D] in
theorem sample_eq (H : Cross G R) (u : Item V I → ℝ) (b : ℝ) :
    sample G R u b = fun x =>
      b * (quad (Gᵀ*combine (atom R) u*G) x - (Gᵀ*combine (atom R) u*G).trace) := by
  funext x
  unfold sample
  congr 1
  have he : statistic (observed G R x) (energies R) u =
      testValue (observed G R x) (energies R) u + varianceCost u (energies R) / 2 := by
    unfold statistic testValue varianceCost
    rw [Finset.sum_div,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold affine piece
    ring
  rw [he]
  unfold energies
  rw [(frame H).test_quad u x,sub_add_cancel]

omit [DecidableEq J] [DecidableEq D] in
theorem sample_measurable (H : Cross G R) (u : Item V I → ℝ) (b : ℝ) :
    Measurable (sample G R u b) := by
  rw [sample_eq H]
  unfold quad dotProduct Matrix.mulVec
  fun_prop

theorem sparse_laplace (H : Cross G R) (cl : Close G ρ) (hr : Radius V ρ η h)
    (hs : Support4 u) (va : varianceCost u (energies R) = 2*c*a)
    (hc : 0 ≤ c) (hc' : c ≤ 5) (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 ≤ L)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (scaled : b^2 * a = L) :
    Laplace (stdGaussian (EuclideanSpace ℝ J)) (sample G R u b) t c h L := by
  let N := combine (atom R) u
  have he : c*a = frob N := by
    rw [show frob N = varianceCost u (energies R) / 2 from (frame H).combine_energy u,va]
    ring
  have herm : (Gᵀ * N * G).IsHermitian :=
    isHermitian_iff_isSymm.mpr (sym_change _ ((frame H).combine_sym u))
  rw [sample_eq H]
  have hn := hr.pos.le
  apply spectral_test herm (hn.trans hr.le) hr.small hr.fine hc hc' ht ht' hl scaled
  · exact test_spectrum H cl hr hs herm (mul_nonneg ht hb)
      ((mul_le_of_le_one_left hb ht').trans hb')
  · rw [he]
    exact lower_change cl hr.le hr.small N
  · rw [he]
    refine ((close_upper cl hn).frob_both (by positivity) N).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hr.le 1) 2) (frob_nonneg N)


end
end RowLP.Stability

