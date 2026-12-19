module
public import Robustness.Quadratic

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Control of both sides of the variance and a uniform bound on the spectrum. -/

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]

theorem lower_frob {P : Matrix X Y ℝ} {c : ℝ}
    (l : ∀ x : Y → ℝ, c * (x ⬝ᵥ x) ≤ (P *ᵥ x) ⬝ᵥ (P *ᵥ x))
    (B : Matrix Y K ℝ) : c * frob B ≤ frob (P*B) := by
  unfold frob
  rw [Finset.mul_sum]
  exact sum_le_sum fun k _ => l (fun j => B j k)

variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J]
    {G : Matrix (Coord V I D) J ℝ} {R : Edge V → Matrix D D ℝ}
    {ρ η t h a b c L : ℝ} {u : Item V I → ℝ}

omit [DecidableEq J] in
theorem lower_change (cl : Close G ρ) (hr : ρ ≤ η) (hη : η ≤ 1)
    (N : Matrix (Coord V I D) (Coord V I D) ℝ) :
    (1-η)^2 * frob N ≤ frob (Gᵀ*N*G) := by
  have l (v : Coord V I D → ℝ) : (1-η)*(v ⬝ᵥ v) ≤ (Gᵀ *ᵥ v) ⬝ᵥ (Gᵀ *ᵥ v) := by
    have hl := (abs_le.mp (cl v)).1
    rw [sub_mulVec,one_mulVec,dotProduct_sub,← mulVec_mulVec,dotProduct_mulVec,
        ← mulVec_transpose] at hl
    linarith only [hl,mul_le_mul_of_nonneg_right hr (self_nonneg v)]
  rw [Matrix.mul_assoc,pow_two,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hη)) (lower_frob l (N*G))
  rw [← frob_transpose (N*G),transpose_mul,← frob_transpose N]
  exact lower_frob l _

def Support4 (u : Item V I → ℝ) : Prop :=
  (∀ p, |u p| ≤ 2) ∧ ∃ U : Finset I, U.card ≤ 4 ∧ ∀ p, p ∉ itemsIn V U → u p = 0

def testWidth (V : Type*) [Fintype V] [LinearOrder V] :=
  16*(Fintype.card (Edge V):ℝ)

omit [DecidableEq J] in
theorem sparse_energy (cross : Cross G R) (cl : Close G ρ) (hp : 0 ≤ ρ)
    (hs : Support4 u) (y : Coord V I D → ℝ) :
    |y ⬝ᵥ (combine (atom R) u *ᵥ y)| ≤ testWidth V * (2*ρ) * (y ⬝ᵥ y) := by
  rcases hs with ⟨hb,U,hU,hu⟩
  let T := itemsIn V U
  have he : combine (atom R) u = ∑ p ∈ T, u p • atom R p := by
    symm
    exact sum_subset (subset_univ T) fun p _ h => by simp [hu p h]
  rw [he,Matrix.sum_mulVec,dotProduct_sum]
  have hc : (T.card : ℝ) ≤ testWidth V := by
    have hc' : T.card = Fintype.card (Edge V)*U.card^2 := by simp [T,itemsIn,pow_two]
    unfold testWidth
    rw [mul_comm]
    exact_mod_cast hc'.le.trans (Nat.mul_le_mul_left (Fintype.card (Edge V)) (Nat.pow_le_pow_left hU 2))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ T, (2*ρ) * (y ⬝ᵥ y) := by
      apply sum_le_sum
      intro p _
      rw [smul_mulVec,dotProduct_smul,smul_eq_mul,abs_mul,mul_assoc]
      exact mul_le_mul (hb p) (atom_small cross cl hp p y) (abs_nonneg _) (by norm_num)
    _ = (T.card:ℝ)*(2*ρ) * (y ⬝ᵥ y) := by rw [sum_const,nsmul_eq_mul,← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (self_nonneg y)


structure Radius (V : Type*) [Fintype V] [LinearOrder V] (ρ η h : ℝ) : Prop where
  pos : 0 < ρ
  le : ρ ≤ η
  small : η ≤ 1
  fine : 35*η ≤ h^2
  narrow : 2 * (testWidth V * (2*ρ) * (1+ρ)) ≤ η/4

theorem radii (V : Type*) [Fintype V] [LinearOrder V] (hp : 0 < h) (hb : h ≤ 1/32) :
    ∃ ρ η, Radius V ρ η h := by
  let η := h^2/35
  have he : 0 < η := by unfold η;positivity
  have he' : η ≤ 1 := by unfold η;nlinarith
  let w := testWidth V
  have hw : 0 ≤ w := by unfold w testWidth;positivity
  let ρ := η/(32*(w+1))
  have hr : 0 < ρ := by unfold ρ;positivity
  have hr' : ρ ≤ η := div_le_self he.le (by linarith)
  refine ⟨ρ,η,hr,hr',he',by unfold η;linarith,?_⟩
  have eq : ρ*(32*(w+1)) = η := div_mul_cancel₀ η (by positivity)
  have hl := mul_le_mul_of_nonneg_left (show 1+ρ ≤ 2 by linarith) (mul_nonneg hw hr.le)
  change 2 * (w * (2*ρ) * (1+ρ)) ≤ _
  linarith only [hl,eq,hr]

theorem test_spectrum (cross : Cross G R) (cl : Close G ρ) (hr : Radius V ρ η h)
    (hs : Support4 u)
    (H : (Gᵀ*combine (atom R) u*G).IsHermitian)
    (hp : 0 ≤ t) (ht : t ≤ 1) (i : J) : |2 * (t*H.eigenvalues i)| ≤ η/4 := by
  have hn := hr.pos.le
  have hw : 0 ≤ testWidth V := by unfold testWidth;positivity
  have bd (x : J → ℝ) : |x ⬝ᵥ ((Gᵀ*combine (atom R) u*G) *ᵥ x)| ≤
      (testWidth V * (2*ρ) * (1+ρ)) * (x ⬝ᵥ x) := by
    rw [quad_change]
    refine (sparse_energy cross cl hn hs (G *ᵥ x)).trans ?_
    rw [mul_assoc (testWidth V * (2*ρ))]
    exact mul_le_mul_of_nonneg_left (close_upper cl hn x) (by positivity)
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ hr.narrow
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) ht).trans
    (eigen_bound H bd i)) (by norm_num)

end
end RowLP.Stability

