module

public import OddSpin.MomentSpace

@[expose] public section
open MeasureTheory Filter
namespace OddSpin.Moment
noncomputable section

variable {H : Space} {x y z v : Box H} {a r s b : ℝ}

lemma Same.symm (h : Same x y) : Same y x := fun i => (h i).symm
lemma Same.trans (h₁ : Same x y) (h₂ : Same y z) : Same x z :=
  fun i => (h₁ i).trans (h₂ i)
lemma Same.pow (h : Same x y) (p : ℕ) : Same (x^p) (y^p) := by
  intro i
  filter_upwards [h i] with t ht
  simp only [Pi.pow_apply,ht]

lemma Same.dot_eq (h : Same x y) (a : ℝ) (v : Box H) : dot a x v = dot a y v := by
  refine tsum_congr fun i => congrArg (weight a i * ·) ?_
  apply integral_congr_ae
  filter_upwards [h i] with t ht
  rw [ht]

lemma dot_sub (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hx : Bdd x r) (hy : Bdd y s) (hv : Bdd v b) :
    dot a (x-y) v = dot a x v - dot a y v := by
  rw [dot,dot,dot,← (dot_sum ha hx hv).tsum_sub (dot_sum ha hy hv)]
  refine tsum_congr fun i => ?_
  rw [← mul_sub,slotProd,slotProd,slotProd]
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub (f := fun t => x i t * v i t) (g := fun t => y i t * v i t)
    ((hx.prod hv).int i) ((hy.prod hv).int i)]

lemma dot_comm (a : ℝ) (x y : Box H) : dot a x y = dot a y x := by
  simp only [dot,slotProd,mul_comm (x _ _) (y _ _)]

lemma dot_zero (h : ∀ i, orthogonal x y i) (a : ℝ) : dot a x y = 0 := by
  simp [dot,show ∀ i, slotProd x y i = 0 from h]

lemma power_slot {p : ℕ} (hx : Cube x) (hy : Cube y) (i : ℕ) :
    slotSq (x^p-y^p) i ≤ (p:ℝ)^2 * slotSq (x-y) i := by
  have hu := (hx.pow p).sub (hy.pow p)
  have hv := hx.sub hy
  have hi : Integrable (fun t => (x^p-y^p) i t ^ 2) (axis H i).law := by
    simp_rw [pow_two]; exact (hu.prod hu).int i
  have hj : Integrable (fun t => (x-y) i t ^ 2) (axis H i).law := by
    simp_rw [pow_two]; exact (hv.prod hv).int i
  rw [slotSq,slotSq,← integral_const_mul]
  apply integral_mono hi (hj.const_mul _)
  intro w
  have hh := pow_le_pow_left₀ (abs_nonneg _)
    (Replica.pow_lip (hx.bd i w) (hy.bd i w) p) 2
  rw [mul_pow,sq_abs,sq_abs] at hh
  exact hh

lemma power_size (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hx : Cube x) (hy : Cube y) (p : ℕ) :
    size a (x^p-y^p) ≤ p * size a (x-y) := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (sq_nonneg' _ _),mul_pow,Real.sq_sqrt (sq_nonneg' _ _),sq_eq,sq_eq,← tsum_mul_left]
  apply (sq_sum ha ((hx.pow p).sub (hy.pow p))).tsum_le_tsum _
    ((sq_sum ha (hx.sub hy)).mul_left _)
  intro i
  rw [mul_left_comm ((p:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left (power_slot hx hy i) (weight_nonneg _ _)

/-- If x is fixed, all contributions of the projection and of the
response to the projected trial vanish against the residual. -/
theorem normal_id {R : Box H → Box H} {p : ℕ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hx : Cube x) (hz : Cube z) (hR : Cube (R (x^p))) (hZ : Cube (R (z^p)))
    (hfix : Same (R (x^p)) x)
    (h₁ : ∀ i, orthogonal z (x-z) i) (h₂ : ∀ i, orthogonal (R (z^p)) (x-z) i) :
    sq a (x-z) = dot a (R (x^p)-R (z^p)) (x-z) := by
  rw [sq,dot_sub ha hx hz (hx.sub hz),dot_zero h₁,
    dot_sub ha hR hZ (hx.sub hz),
    dot_zero h₂, hfix.dot_eq]

end
end OddSpin.Moment
