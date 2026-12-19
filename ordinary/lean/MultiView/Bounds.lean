module

public import MultiView.Program

@[expose] public section

/-! Polynomial bounds sufficient for a finite-precision implementation. -/

namespace MultiView.Many.Finite
open MultiView.Gaussian MultiView.Information Matrix Finset Real
open ProbabilityTheory MeasureTheory Filter Topology
noncomputable section

/-- A loose bound on the total energy of the latent normals, uniform
even when the dimension is much larger than the number of objects. -/
def radius (J : Type*) [Fintype J] (n : ℕ) : ℕ := 2 * Fintype.card J + n

theorem tail (J : Type*) [Fintype J] [DecidableEq J] (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ J)).real
      {x | (radius J n:ℝ) < x.ofLp ⬝ᵥ x.ofLp} ≤ exp (-(1/16)*(n:ℝ)) := by
  let B : Matrix J J ℝ := 1
  have h : B.IsHermitian := isHermitian_one
  have he (i : J) : |2 * (1 / 16 * h.eigenvalues i)| ≤ 1 / 4 := by
    have hn (v : J → ℝ) : |v ⬝ᵥ (B *ᵥ v)| ≤ 1 * (v ⬝ᵥ v) := by
      simp [B,abs_of_nonneg (self_nonneg v)]
    rw [abs_mul,abs_mul]
    norm_num
    linarith only [eigen_bound h hn i]
  let V : ℝ := 2 * Fintype.card J
  have hs : (1+1)*(1 / 16:ℝ)^2*(B*B).trace ≤ (1/16)*V/2 := by
    simp only [B, one_mul, trace_one, V]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)]
  obtain ⟨hi,hm⟩ := quadratic_moment h le_rfl he hs
  let X (x : EuclideanSpace ℝ J) := quad B x - B.trace - V/2
  refine (measureReal_mono (s₂ := {x | (n:ℝ) ≤ X x}) ?_ (measure_ne_top _ _)).trans ?_
  · intro x hx
    change (n:ℝ) ≤ X x
    change (radius J n:ℝ) < x.ofLp ⬝ᵥ x.ofLp at hx
    simp only [radius,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hx
    simp only [X,quad,B,one_mulVec,trace_one,V]
    linarith
  · exact (measure_ge_le_exp_mul_mgf (X := X) _ (by norm_num : (0:ℝ) ≤ 1/16) hi).trans
      (mul_le_of_le_one_right (exp_pos _).le hm)

variable {V D : Type*} [Fintype V] [LinearOrder V] [Fintype D] [DecidableEq D]

def bound (V D : Type*) [Fintype V] [Fintype D] (n : ℕ) : ℕ :=
  2*radius (Input V (Fin n) D) n + 2

theorem two_le (V D : Type*) [Fintype V] [Fintype D] (n : ℕ) : 2 ≤ bound V D n := by
  unfold bound
  omega

theorem raw_bound {n : ℕ} {C : Joint V D} (hc : C.PosDef) (hs : Small C 1)
    (x : EuclideanSpace ℝ (Input V (Fin n) D))
    (hx : x.ofLp ⬝ᵥ x.ofLp ≤ (radius (Input V (Fin n) D) n:ℝ))
    (σ : Orders V (Fin n)) (r : Coord V (Fin n) D) :
    |display σ (synth (Fin n) C *ᵥ x.ofLp) r| ≤ bound V D n := by
  let Y := synth (Fin n) C *ᵥ x.ofLp
  let j : Coord V (Fin n) D := ((r.1.1,σ r.1.1 r.1.2),r.2)
  have hv : Y ⬝ᵥ Y ≤ (1+1) * (x.ofLp ⬝ᵥ x.ofLp) :=
    close_upper (close hc hs) (by norm_num) x.ofLp
  have hq : Y j * Y j ≤ Y ⬝ᵥ Y := single_le_sum
    (f := fun a => Y a * Y a) (fun a _ => mul_self_nonneg _) (mem_univ j)
  change |Y j| ≤ (bound V D n:ℝ)
  simp only [bound,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Y j - 1),sq_nonneg (Y j + 1)]

theorem covariance_bound {C : Joint V D} (hc : C.PosDef) (hs : Small C 1)
    (a b : V × D) : |C a b| ≤ 2 := by
  let e (i : V × D) : V × D → ℝ := Pi.single i 1
  have h := polar (B := C - 1) (by
    rw [transpose_sub,transpose_one,← conjTranspose_eq_transpose_of_trivial,hc.1.eq])
      hs (e a) (e b)
  simp only [e,mulVec_single,single_dotProduct, MulOpposite.op_one,one_smul,one_mul,
    col, transpose_apply, Pi.single_eq_same, Matrix.sub_apply] at h
  by_cases ha : a = b
  · rw [ha,one_apply_eq] at h
    rw [ha]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  · rw [one_apply_ne ha,sub_zero] at h
    linarith

end
end MultiView.Many.Finite
