module
public import Robustness.Array
public import Robustness.Switch

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Sharp upper bound by transpositions across any selected minimum cut. -/

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {C : Joint V D} {R : Edge V → Matrix D D ℝ} {B : Finset V}
    {ρ η t h a b c L : ℝ} {l : ℕ}

def NearSwap (r : V) (w : Tuple V I → ℝ) (B : Finset V) (g : ℝ) : Prop :=
  ∃ i j : I, i ≠ j ∧ value w (truth r) - value w (switched r B i j) < 4*g

theorem normalization (hl : 0 < L) (ha : L ≤ a) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ b^2*a = L ∧ b*√(a*L) = L := by
  have hp := hl.trans_le ha
  have hs : 0 < √(a*L) := by positivity
  refine ⟨L/√(a*L),by positivity,?_,?_,div_mul_cancel₀ _ hs.ne'⟩
  · rw [div_le_one hs]
    exact (le_sqrt (by positivity) (by positivity)).mpr
      (by rw [pow_two];exact mul_le_mul_of_nonneg_right ha hl.le)
  · rw [div_pow,sq_sqrt (by positivity)]
    field_simp

theorem near_of_sample {i j : I} (r : V) (hij : i ≠ j)
    (minimizes : boundary (energies R) B = a) {z : ℝ}
    (hb : 0 < b) (eq : b*√(a*L) = L) (x : EuclideanSpace ℝ (Input V I D))
    (hw : 4*(1-z)*L <
       sample (Raw.generation I C) R (swapCoeff B i j) b x) :
    NearSwap r (weight (observed (Raw.generation I C) R x)) B
      (a/2-(1-z)*√(a*L)) := by
  refine ⟨i,j,hij,?_⟩
  apply lt_of_mul_lt_mul_left _ hb.le
  unfold sample at hw
  rw [swap_statistic r _ _ _ hij,minimizes,←eq] at hw
  linarith only [hw]

theorem near_swap_bound {n : ℕ} (r : V) (hn : 2 ≤ n)
    (cross : Cross (Raw.generation (Fin n) C) R)
    (cl : Close (Raw.generation (Fin n) C) ρ) (hr : Radius V ρ η h)
    (minimizes : boundary (energies R) B = a) (ha : log n ≤ a)
    (hp : 0 < h) (hh : h ≤ 1/32) {z : ℝ} (hz : 16*h ≤ z) :
    (stdGaussian (EuclideanSpace ℝ (Input V (Fin n) D))).real
      {x | ¬NearSwap r (weight (observed (Raw.generation (Fin n) C) R x)) B
        (a/2-(1-z)*√(a*log n))} ≤ 19*loss h (log n) := by
  obtain ⟨l,P,Q,hl,hnl,p,q,pq⟩ := halves hn
  have hl' : 0 < log n := log_pos (by exact_mod_cast (show 1 < n from hn))
  obtain ⟨b,hb,hb',hs,eq⟩ := normalization hl' ha
  have M := swap_tests cross cl hr minimizes hp hh hl'.le hb.le hb' hs P Q p q pq
  apply le_trans _ (M.extreme hp hh hz hl'.le hl (by rw [exp_log (by positivity)];exact hnl))
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x hx ⟨i,hi⟩
  exact hx (near_of_sample r (pq i.1 i.2) minimizes hb eq x hi)


end
end RowLP.Stability

