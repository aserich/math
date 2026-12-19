module

public import OddSpin.Joining

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal RealInnerProductSpace

namespace OddSpin.Join

noncomputable section

/-!
From a tree expansion to Poisson concavity. We index all trees, even
and odd together, by ι. The hypotheses on F are a linear growth bound
and the insertion expansion for two independent fixed-count lists.
They do not presume a positive semidefinite kernel or concavity.
-/

/-- Combining the two positive spin weights in each list. -/
theorem join_weights {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) :
    (x*u+y*v)/2 = (x+y)/2 * ((u+v)/2) * (1+(x-y)/(x+y)*((u-v)/(u+v))) := by
  field_simp
  ring

/-- Sign-averaged log kernel before mixing lists or imposing a hierarchy. -/
theorem sign_series {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    HasSum (fun n : ℕ => u^(2*(n+1)) * v^(2*(n+1)) / (2*(n+1:ℝ)))
      (-(Real.log (1+u*v)+Real.log (1-u*v))/2) := by
  have huv : |u*v| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv.le).trans_lt hu
  have hs : |(u*v)^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) huv (by decide)
  have hp := Real.hasSum_pow_div_log_of_abs_lt_one hs
  have h₁ : 0 < 1+u*v := by linarith [(abs_lt.mp huv).1]
  have h₂ : 0 < 1-u*v := by linarith [(abs_lt.mp huv).2]
  rw [← Real.log_mul h₁.ne' h₂.ne', show (1+u*v)*(1-u*v)=1-(u*v)^2 by ring]
  refine (hp.div_const 2).congr_fun fun n => ?_
  rw [← pow_mul, mul_pow]
  field_simp

/-- An odd replica moment vanishes by simultaneous reversal on a probability space. -/
theorem odd_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {e : Ω ≃ᵐ Ω} (h : MeasurePreserving e μ μ) {k : ℕ} (hk : Odd k)
    (f : Fin k → Ω → ℝ) (hf : ∀ i w, f i (e w) = -f i w) :
    (∫ w, ∏ i, f i w ∂μ) = 0 := by
  have eq := h.integral_comp' (fun w => ∏ i, f i w)
  simp_rw [hf, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hk.neg_one_pow,
    neg_one_mul, integral_neg] at eq
  linarith

variable {ι : Type*} {w : ι → ℝ} {M : Counts → ι → ℝ} {F : Counts → ℝ}

def gram (w : ι → ℝ) (M : Counts → ι → ℝ) (n : Counts) (i : ι) :=
  Real.sqrt (w i) * M n i

theorem gram_product (hw : ∀ i, 0 ≤ w i) (M : Counts → ι → ℝ) (n m : Counts) (i : ι) :
    gram w M n i * gram w M m i = w i * M n i * M m i := by
  unfold gram
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i)]
  ring

theorem build_gram {C : ℝ} (hg : ∀ n, |F n| ≤ C * size n)
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ n m, HasSum (fun i => w i * M n i * M m i) (F n+F m-F (n+m))) :
    ∃ R : Counts → lp (fun _ : ι => ℝ) 2,
      Joining F R C ∧ ∀ n i, (R n).val i = gram w M n i := by
  have hm (n : Counts) : Memℓp (E := fun _ : ι => ℝ) (gram w M n) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine ((hs n n).congr_fun ?_).summable
    intro i
    norm_num [Real.norm_eq_abs, sq_abs]
    rw [sq, gram_product hw]
  let R : Counts → lp (fun _ : ι => ℝ) 2 := fun n => ⟨gram w M n,hm n⟩
  refine ⟨R,⟨hg,?_⟩,fun _ _ => rfl⟩
  intro n m
  have hs' : HasSum (fun i => w i * M n i * M m i) ⟪R n,R m⟫ := by
    refine (lp.hasSum_inner (𝕜 := ℝ) (R n) (R m)).congr_fun ?_
    intro i
    rw [Real.inner_apply]
    exact (gram_product hw M n m i).symm
  linarith [(hs n m).unique hs']

/-- Tree index i has k i leaves and nonnegative weight Q/k.
    The input is the ordinary (alternating) insertion series and
    odd moment cancellation, not its sign-averaged consequence. -/
structure Expansion (F : Counts → ℝ) (M : Counts → ι → ℝ)
    (k : ι → ℕ) (w : ι → ℝ) (C : ℝ) : Prop where
  growth : ∀ n, |F n| ≤ C * size n
  weight : ∀ i, 0 ≤ w i
  odd : ∀ n i, Odd (k i) → M n i = 0
  insert : ∀ n m, HasSum (fun i => -(-1:ℝ)^(k i) * w i * M n i * M m i)
    (F (n+m) - (F n + F m))

variable {C : ℝ} {k : ι → ℕ}

theorem Expansion.even (h : Expansion F M k w C) (n m : Counts) :
    HasSum (fun i => w i * M n i * M m i) (F n+F m-F (n+m)) := by
  rw [← neg_sub]
  refine (h.insert n m).neg.congr_fun ?_
  intro i
  rcases Nat.even_or_odd (k i) with he | ho
  · rw [he.neg_one_pow]
    ring
  · simp [h.odd n i ho]

theorem Expansion.concave (h : Expansion F M k w C) (d : ℝ≥0) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (site F d) := by
  obtain ⟨_,hj,_⟩ := build_gram h.growth h.weight h.even
  exact hj.concave d

end
end OddSpin.Join
