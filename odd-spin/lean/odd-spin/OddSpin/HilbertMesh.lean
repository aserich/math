module
public import OddSpin.BorelDomain
public import OddSpin.DomainMean
public import OAI.Probability.DilutedSpin.ConvexBounds

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Coordinatewise mean-square topology in Lemma 6.1
Moment coordinates have a common bound 1. Thus the product
mean-square topology is exactly the product L¹ topology here. -/
open Set OneStep Moment
variable {x y : Box forest} {v : ℕ → Box forest}

def meanSquare (x y : Box forest) (i : ℕ) :=
  ∫ t, (x i t - y i t)^2 ∂(axis forest i).law

def InMeanSquare (u : ℕ → Box forest) (x : Box forest) :=
  ∀ i, Tendsto (fun j => meanSquare (u j) x i) atTop (𝓝 0)

lemma ms_upper (hx : Cube x) (hy : Cube y) (i : ℕ) :
    meanSquare x y i ≤ 2*distAt x y i := by
  let f := (x-y) i
  have hh : MemLp f 2 (axis forest i).law := MemLp.of_bound
    ((hx.sub hy).meas i).aestronglyMeasurable 2
    (Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le
      ((hx.sub hy).bd i t |>.trans (by norm_num)))
  rw [distAt,←integral_const_mul]
  refine integral_mono hh.integrable_sq (((hx.sub hy).int i).abs.const_mul _) fun t => ?_
  have h : |f t| ≤ 1+1 := (hx.sub hy).bd i t
  change f t ^ 2 ≤ 2*|f t|
  rw [← sq_abs,_root_.sq]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

lemma ms_lower (hx : Cube x) (hy : Cube y) (i : ℕ) :
    distAt x y i ≤ Real.sqrt (meanSquare x y i) :=
  OAI.DilutedSpinGlass.integral_abs_le_sqrt_sq (f:=(x-y) i) _
    (MemLp.of_bound ((hx.sub hy).meas i).aestronglyMeasurable (1+1)
      (Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le ((hx.sub hy).bd i t)))

theorem mean_square_iff (hv : ∀ j, Cube (v j)) (hx : Cube x) :
    InMeanSquare v x ↔ Approaches v x := by
  constructor
  · intro h i
    have hu := (h i).sqrt
    rw [Real.sqrt_zero] at hu
    exact squeeze_zero (fun _ => dist_ge ..) (fun j => ms_lower (hv j) hx i) hu
  intro h i
  have hu := (h i).const_mul 2
  rw [mul_zero] at hu
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun j => ms_upper (hv j) hx i) hu

/-- Compactness with the coordinate topology of the paper. -/
theorem compact_in_mean_square (hv : ∀ j, v j ∈ domain) :
    ∃ x ∈ domain, ∃ φ : ℕ → ℕ, StrictMono φ ∧ InMeanSquare (v ∘ φ) x := by
  obtain ⟨x,hx,φ,hφ,h⟩ := domain_compact v hv
  exact ⟨x,hx,φ,hφ,(mean_square_iff (fun _ => (hv _).1) hx.1).mpr h⟩


end
end OddSpin.Layer
