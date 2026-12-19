module

public import MultiView.Limit

@[expose] public section

/-!
An explicit, non-vacuous specialization. The three views are noisy measurements
of a common d-vector. Each correlation is ρ, and each marginal is white.
The final theorem sets the signal ratio to any fixed b > 2.
-/

namespace MultiView.Common
open MultiView.Three MultiView.Gaussian MultiView.Blocks Matrix Real MeasureTheory
open ProbabilityTheory Finset Filter Topology
noncomputable section

variable {I D : Type*} [DecidableEq I] [DecidableEq D] [Fintype I] [Fintype D]

abbrev Source (I D : Type*) := Option (Fin 3) × I × D

/-- The 'none' coordinate is common to the views. A 'some' coordinate is
specific to a single view. -/
def mixing (ρ : ℝ) : Matrix (Coord I D) (Source I D) ℝ :=
  Matrix.of fun x y =>
    if (x.1.2,x.2) = y.2 then
      match y.1 with
      | none => √ρ
      | some k => if x.1.1 = k then √(1-ρ) else 0
    else 0

def blocks (D : Type*) [DecidableEq D] (ρ : ℝ) (_ : Fin 3) : Matrix D D ℝ :=
  Matrix.diagonal fun _ => ρ

theorem mixing_apply (ρ : ℝ) (x : Source I D → ℝ) (k : Fin 3) (i : I) (d : D) :
    (mixing ρ *ᵥ x) ((k,i),d) =
      √ρ * x (none,i,d) + √(1-ρ) * x (some k,i,d) := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [mixing, Matrix.of_apply, ite_mul, zero_mul]
  simp

theorem gram_apply {ρ : ℝ} (hn : 0 ≤ ρ) (hu : ρ ≤ 1)
    (x y : Coord I D) :
    ((mixing ρ : Matrix (Coord I D) (Source I D) ℝ) * (mixing ρ : Matrix (Coord I D) (Source I D) ℝ)ᵀ) x y =
      if (x.1.2,x.2) = (y.1.2,y.2) then (if x.1.1 = y.1.1 then 1 else ρ) else 0 := by
  rcases x with ⟨⟨a,i⟩,d⟩
  rcases y with ⟨⟨b,j⟩,e⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [mixing, Matrix.of_apply, transpose_apply, ite_mul, zero_mul]
  by_cases h : (j,e) = (i,d)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    by_cases hab : a = b
    · subst b
      simp [← sq, Real.sq_sqrt hn, Real.sq_sqrt (sub_nonneg.mpr hu)]
    · simp [hab, Ne.symm hab, ← sq, Real.sq_sqrt hn]
  · have hh : ¬(j = i ∧ e = d) := fun his => h (Prod.ext his.1 his.2)
    have hh' : ¬(i = j ∧ d = e) := fun his => h (Prod.ext his.1.symm his.2.symm)
    simp [hh, hh']

theorem cross {ρ : ℝ} (hn : 0 ≤ ρ) (hu : ρ ≤ 1) :
    Cross (mixing ρ : Matrix (Coord I D) (Source I D) ℝ) (blocks D ρ) := by
  intro p d e
  rw [gram_apply hn hu]
  have hne : src p.1 ≠ dst p.1 := ne_of_lt (oriented p.1)
  simp [left, right, hne, blocks, Matrix.diagonal_apply, ite_and]

omit [DecidableEq I] [DecidableEq D] [Fintype D] in
theorem row_bound {B : Matrix I I ℝ} {h : ℝ} (hs : Bᵀ = B)
    (hb : ∀ i, ∑ j, |B i j| ≤ h) (x : I → ℝ) :
    |x ⬝ᵥ (B *ᵥ x)| ≤ h * (x ⬝ᵥ x) := by
  have one (i j : I) : |x i * (B i j * x j)| ≤
      (|B i j| * (x i * x i) + |B j i| * (x j * x j)) / 2 := by
    have hij : B j i = B i j := congrArg (fun C : Matrix I I ℝ => C i j) hs
    rw [hij, abs_mul, abs_mul]
    have ht : 2 * |x i| * |x j| ≤ x i*x i + x j*x j := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg (B i j))]
  have sums : (∑ i, ∑ j, |B i j| * (x i * x i)) ≤ h * (x ⬝ᵥ x) := by
    rw [dotProduct, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hb i) (mul_self_nonneg _)
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => one i j)) ?_
  simp only [← Finset.sum_div, sum_add_distrib]
  rw [sum_comm (f := fun i j => |B j i| * (x j * x j))]
  rw [dotProduct, Finset.mul_sum] at sums
  linarith


theorem close {ρ : ℝ} (hn : 0 ≤ ρ) (hu : ρ ≤ 1) :
    Close (mixing ρ : Matrix (Coord I D) (Source I D) ℝ) (3*ρ) := by
  let G : Matrix (Coord I D) (Source I D) ℝ := mixing ρ
  apply row_bound (B := G*Gᵀ-1) (by simp)
  rintro ⟨⟨k,i⟩,d⟩
  rw [coord_sum, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _k : Fin 3, ρ := by
      apply sum_le_sum
      intro l _
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · rw [sum_eq_single_of_mem d (mem_univ _)]
        · by_cases h : k = l <;>
            simp [Matrix.sub_apply, G, gram_apply hn hu, h, abs_of_nonneg hn]
          exact hn
        · intro e _ he
          simp [Matrix.sub_apply, G, gram_apply hn hu, Ne.symm he]
      · intro j _ hj
        simp [Matrix.sub_apply, G, gram_apply hn hu, Ne.symm hj]
    _ = _ := by simp

omit [DecidableEq I] [Fintype I] in
theorem energy_common (ρ : ℝ) (k : Fin 3) :
    frob (blocks D ρ k) = (Fintype.card D : ℝ) * ρ^2 := by
  simp [blocks, frob, dotProduct, diagonal_apply, pow_two]

def failure (n d : ℕ) (ρ : ℝ) : ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Source (Fin n) (Fin d)))).real
    {x | ¬Recovers (transformed (observed (mixing ρ) (blocks (Fin d) ρ) x)
      ((d:ℝ)*ρ^2) ((d:ℝ)*ρ^2) ((d:ℝ)*ρ^2))}

/-- In three equally correlated lists the sufficient energy per pair
approaches 2 log n. There is no assumption on how fast the dimension grows,
beyond what is implied by the hypotheses. -/
theorem common_three (d : ℕ → ℕ) (ρ : ℕ → ℝ)
    (hn : ∀ᶠ n in atTop, 0 ≤ ρ n) (ht : Tendsto ρ atTop (𝓝 0))
    {b : ℝ} (hb : 2 < b)
    (hs : ∀ᶠ n : ℕ in atTop, b * log n ≤ (d n:ℝ)*(ρ n)^2) :
    Tendsto (fun n => failure n (d n) (ρ n)) atTop (𝓝 0) := by
  let G (n : ℕ) : Matrix (Coord (Fin n) (Fin (d n))) (Source (Fin n) (Fin (d n))) ℝ :=
    mixing (ρ n)
  let R (n : ℕ) := blocks (Fin (d n)) (ρ n)
  have hu := ht.eventually_le_const (by norm_num : (0:ℝ)<1)
  have hc : ∀ᶠ n in atTop, Cross (G n) (R n) := by
    filter_upwards [hn, hu] with n h1 h2
    exact cross h1 h2
  have hw (h : ℝ) (hh : 0 < h) : ∀ᶠ n in atTop, Close (G n) h := by
    filter_upwards [hn, hu, ht.eventually_le_const (show 0 < h/3 by linarith)] with n h1 h2 h3
    intro v
    exact (close h1 h2 v).trans (mul_le_mul_of_nonneg_right (by linarith) (self_nonneg _))
  have he (n : ℕ) (k : Fin 3) : frob (R n k) = (d n:ℝ)*(ρ n)^2 := by
    simp only [R, energy_common, Fintype.card_fin]
  have h := gaussian_three G R hc hw (γ := 2*b-4) (by linarith) (by
    filter_upwards [hs] with n hs'
    simp only [he, and_self]
    linarith)
  simp only [he] at h
  exact h

/-- A concrete sequence in the range between the two previous guarantees.
Here d = n and b may be any real number strictly larger than 2. -/
theorem fixed_ratio (b : ℝ) (hb : 2 < b) :
    Tendsto (fun n : ℕ => failure n n (√(b * log n / n))) atTop (𝓝 0) := by
  refine common_three (fun n => n) (fun n => √(b * log n / n))
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hb ?_
  · have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have ht := (hl.const_mul b).sqrt
    simpa only [mul_zero, sqrt_zero, ← mul_div_assoc] using ht
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have he : 1 < (n:ℝ) := by exact_mod_cast hn
    have hlog := log_pos he
    have hp : 0 < b := by linarith
    have hnp : 0 < (n:ℝ) := by linarith
    rw [sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)

end
end MultiView.Common
