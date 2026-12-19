module

public import OddSpin.Midpoint

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal RealInnerProductSpace

namespace OddSpin.Join

noncomputable section

/-!
Concavity from the fixed-count joining identity. The two labels are any
two laws of unary marks. F counts the expected log integral and R the
feature vector with even tree coordinates weighted by √(Q_k(T)/k).
-/

def pressure (F : Counts → ℝ) (r : Rates) : ℝ := ∫ n, F n ∂law r
def site (F : Counts → ℝ) (d : ℝ≥0) (t : ℝ) : ℝ := pressure F (rates d t)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

structure Joining (F : Counts → ℝ) (R : Counts → E) (C : ℝ) : Prop where
  growth : ∀ n, |F n| ≤ C * size n
  identity : ∀ n m, F (n+m) = F n + F m - ⟪R n, R m⟫

def features (R : Counts → E) (r : Rates) : E := ∫ n, R n ∂law r

namespace Joining

variable {F : Counts → ℝ} {R : Counts → E} {C : ℝ}

omit [CompleteSpace E] in
theorem int_log (h : Joining F R C) (r : Rates) : Integrable F (law r) := by
  apply ((size_integrable r).const_mul C).mono' .of_discrete
  exact Eventually.of_forall (fun n => by rw [Real.norm_eq_abs]; exact h.growth n)

omit [CompleteSpace E] in
theorem bound (h : Joining F R C) (d : ℝ≥0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |site F d t| ≤ C*d := by
  let r := rates d t
  change |∫ n, F n ∂law r| ≤ _
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ n, ‖F n‖ ∂law r := norm_integral_le_integral_norm _
    _ ≤ ∫ n, C * size n ∂law r := by
      apply integral_mono (h.int_log r).norm ((size_integrable r).const_mul C)
      intro n
      simp only [Real.norm_eq_abs]
      exact h.growth n
    _ = _ := by rw [integral_const_mul, size_mean, rates_masses d ht]

omit [CompleteSpace E] in
theorem feature_bound (h : Joining F R C) (n : Counts) : ‖R n‖^2 ≤ 4*C*size n := by
  have a := (abs_le.mp (h.growth n)).2
  have b := (abs_le.mp (h.growth (n+n))).1
  rw [h.identity, real_inner_self_eq_norm_sq, size_add] at b
  linarith

omit [CompleteSpace E] in
theorem int_feat (h : Joining F R C) (r : Rates) : Integrable R (law r) := by
  apply ((integrable_const (1:ℝ)).add ((size_integrable r).const_mul (4*C))).mono' .of_discrete
  refine Eventually.of_forall fun n => ?_
  change ‖R n‖ ≤ 1 + 4*C*size n
  nlinarith [h.feature_bound n, sq_nonneg (‖R n‖-1)]

theorem join_mean (h : Joining F R C) (r s : Rates) :
    pressure F (r+s) = pressure F r + pressure F s - ⟪features R r, features R s⟫ := by
  have hi := h.int_log (r+s)
  rw [law_add] at hi
  unfold pressure features
  rw [law_add, integral_conv hi]
  have aux (n : Counts) : (∫ m, F (n+m) ∂law s) = F n + (∫ m, F m ∂law s) -
      ⟪(∫ m, R m ∂law s), R n⟫ := by
    simp_rw [h.identity]
    rw [integral_sub (f := fun m => F n + F m) ((integrable_const (F n)).add (h.int_log s))
      ((h.int_feat s).const_inner _), integral_add (integrable_const _) (h.int_log s),
      integral_inner (h.int_feat s), real_inner_comm]
    simp
  simp_rw [aux]
  rw [integral_sub (f := fun n => F n + (∫ m, F m ∂law s)) ((h.int_log r).add (integrable_const (∫ m, F m ∂law s)))
      ((h.int_feat r).const_inner _), integral_add (h.int_log r) (integrable_const _),
      integral_inner (h.int_feat r), real_inner_comm]
  simp

/-- Exact, nonnegative midpoint gap in the full Poisson law. -/
theorem midpoint (h : Joining F R C) (d : ℝ≥0) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    2 * site F d ((s+t)/2) - (site F d s + site F d t) =
       ‖features R (rates (d/2) s) - features R (rates (d/2) t)‖^2 := by
  unfold site
  rw [rates_mid d hs ht, rates_double d hs, rates_double d ht, h.join_mean,
      h.join_mean, h.join_mean, norm_sub_sq_real,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- Concavity along a segment of mark laws at every intensity. -/
theorem concave (h : Joining F R C) (d : ℝ≥0) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (site F d) := by
  apply concave_of_midpoint (B := C*d) _ (fun _ ht => h.bound d ht)
  intro s hs t ht
  exact sub_nonneg.mp ((h.midpoint d hs ht).symm ▸
    (by positivity : 0 ≤ ‖features R (rates (d/2) s) - features R (rates (d/2) t)‖^2))

end Joining

end
end OddSpin.Join
