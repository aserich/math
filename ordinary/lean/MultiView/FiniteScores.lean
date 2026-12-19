module

public import MultiView.Quantize

@[expose] public section

/-! Pass input errors through the bilinear forms, energies and whole tuples. -/

namespace MultiView.Many.Finite
open MultiView.Gaussian Matrix Finset
noncomputable section

variable {V I D : Type*} [Fintype V] [LinearOrder V] [Fintype D]
  (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ) {N m : ℕ}

def entries (m N : ℕ) (R : Edge V → Matrix D D ℝ) : Edge V → Matrix D D ℝ :=
  fun p => Matrix.of fun d e => q m N (R p d e)

def data (m N : ℕ) (Y : Coord V I D → ℝ) : Coord V I D → ℝ :=
  fun i => q m N (Y i)

def pairScore (p : Item V I) : ℝ :=
  score (Fintype.card V) (frob (R p.1)) (pairValue R Y p)

omit [Fintype V] in
theorem raw_formula (p : Item V I) :
    pairValue R Y p =
      ∑ d, ∑ e, Y (left p,d) * R p.1 d e * Y (right p,e) := by
  simp only [pairValue,dotProduct,row,Matrix.mulVec, Finset.mul_sum,mul_assoc]

omit [Fintype V] in
theorem energy_error (hn : 0 < N) (hr : ∀ p d e, |R p d e| ≤ m) (p : Edge V) :
    |frob (entries m N R p) - frob (R p)| ≤
      (Fintype.card D:ℝ)*((Fintype.card D:ℝ)*(2*(1/N:ℝ)*((m:ℝ)+1))) := by
  unfold frob dotProduct
  apply sum_error
  intro e
  apply sum_error
  intro d
  exact product_error (by positivity) (by positivity)
    ((hr p d e).trans (by simp)) (q_bound m hn _) (q_error hn (hr p d e)) (q_error hn (hr p d e))

omit [Fintype V] in
theorem raw_error (hn : 0 < N) (hr : ∀ p d e, |R p d e| ≤ m) (hy : ∀ j, |Y j| ≤ m)
    (p : Item V I) :
    |pairValue (entries m N R) (data m N Y) p - pairValue R Y p| ≤
      (Fintype.card D:ℝ)*((Fintype.card D:ℝ)*(3*(1/N:ℝ)*((m:ℝ)+1)^2)) := by
  rw [raw_formula,raw_formula]
  apply sum_error
  intro d
  apply sum_error
  intro e
  exact triple_error (by positivity) (by positivity)
    ((hy _).trans (by simp)) ((hr p.1 d e).trans (by simp)) (q_bound m hn _) (q_bound m hn _)
    (q_error hn (hy _)) (q_error hn (hr p.1 d e)) (q_error hn (hy _))

theorem pair_error (hn : 0 < N) (hr : ∀ p d e, |R p d e| ≤ m) (hy : ∀ j, |Y j| ≤ m)
    (p : Item V I) :
    |pairScore (entries m N R) (data m N Y) p - pairScore R Y p| ≤
      5*(Fintype.card D:ℝ)^2*(1/N:ℝ)*((m:ℝ)+1)^2 := by
  refine (score_error _ (raw_error R Y hn hr hy p) (energy_error R hn hr p.1)).trans ?_
  have hm : (m:ℝ)+1 ≤ ((m:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  linarith only [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (Fintype.card D:ℝ)^2*(1/N:ℝ) by positivity)]

def scale (V D : Type*) [Fintype V] [LinearOrder V] [Fintype D] (m : ℕ) : ℕ :=
  10*(Fintype.card (Edge V)+1)*(Fintype.card D+1)^2*(m+1)^2

theorem scale_pos (V D : Type*) [Fintype V] [LinearOrder V] [Fintype D] (m : ℕ) :
    0 < scale V D m := by unfold scale; positivity

theorem cost_error (hr : ∀ p d e, |R p d e| ≤ m) (hy : ∀ j, |Y j| ≤ m) (e : Tuple V I) :
    |costs (entries m (scale V D m) R) (data m (scale V D m) Y) e - costs R Y e| ≤ 1/2 := by
  have hh := sum_error _ _ _ (fun p => pair_error R Y (scale_pos V D m) hr hy (entry e p))
  refine hh.trans ?_
  have hp : 0 < (scale V D m:ℝ) := by exact_mod_cast scale_pos V D m
  field_simp
  simp only [scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have h : 10*(Fintype.card (Edge V):ℝ)*(Fintype.card D:ℝ)^2*((m:ℝ)+1)^2 ≤
      10*((Fintype.card (Edge V):ℝ)+1)*((Fintype.card D:ℝ)+1)^2*((m:ℝ)+1)^2 := by
    gcongr <;> simp
  linarith only [h]


/-- These integer weights use only the two tables of bounded grid codes,
for observations and covariance entries. -/
def weights (m : ℕ) (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ)
    (e : Tuple V I) : ℤ :=
  let N := scale V D m
  ⌊costs (entries m N R) (data m N Y) e + 1/2⌋

theorem weights_error (hr : ∀ p d e, |R p d e| ≤ m) (hy : ∀ j, |Y j| ≤ m) (e : Tuple V I) :
    |(weights m R Y e:ℝ) - costs R Y e| ≤ 1 := by
  have err := abs_le.mp (cost_error R Y hr hy e)
  let a := costs (entries m (scale V D m) R) (data m (scale V D m) Y) e
  change |(⌊a+1/2⌋:ℝ) - costs R Y e| ≤ 1
  change -(1/2:ℝ) ≤ a - costs R Y e ∧ a - costs R Y e ≤ 1/2 at err
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (a+1/2)],
    by linarith [Int.floor_le (a+1/2)]⟩

theorem score_bound (m : ℕ) (e : Tuple V I) :
    |costs (entries m (scale V D m) R) (data m (scale V D m) Y) e| ≤
      (Fintype.card (Edge V):ℝ)*((Fintype.card D:ℝ)*((Fintype.card D:ℝ)*((m:ℝ)+1)^3)) := by
  unfold costs weight
  apply sum_bound
  intro p
  unfold transformed
  rw [abs_of_nonneg (score_nonneg _ _ _)]
  refine (score_le _ _ (frob_nonneg _)).trans ?_
  rw [raw_formula]
  apply sum_bound
  intro d
  apply sum_bound
  intro e
  simp only [data,entries,Matrix.of_apply,abs_mul,pow_succ,pow_zero,one_mul]
  have h := q_bound m (scale_pos V D m)
  exact mul_le_mul (mul_le_mul (h _) (h _) (abs_nonneg _) (by positivity))
    (h _) (abs_nonneg _) (by positivity)

def cap (V D : Type*) [Fintype V] [LinearOrder V] [Fintype D] (m : ℕ) : ℕ :=
  Fintype.card (Edge V) * (Fintype.card D * (Fintype.card D * (m+1)^3)) + 1

/-- Coefficients stay bounded for all inputs, including extreme outliers. -/
theorem weights_bound (m : ℕ) (e : Tuple V I) : |weights m R Y e| ≤ (cap V D m:ℤ) := by
  let a := costs (entries m (scale V D m) R) (data m (scale V D m) Y) e
  have he : |a| ≤ (cap V D m:ℝ)-1 := by
    simpa only [cap,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,
      add_sub_cancel_right,a] using score_bound R Y m e
  have hh : |(weights m R Y e:ℝ)| ≤ (cap V D m:ℝ) := by
    change |(⌊a+1/2⌋:ℝ)| ≤ _
    exact abs_le.mpr ⟨by linarith [(abs_le.mp he).1,Int.lt_floor_add_one (a+1/2)],
      by linarith [(abs_le.mp he).2, Int.floor_le (a+1/2)]⟩
  exact_mod_cast hh

end
end MultiView.Many.Finite
