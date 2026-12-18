module
public import Selection.Posterior

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {u v : S → ℝ} {p q : Dist S}

/-- Size for global convergence of series of test functions. -/
def vol (u : S → ℝ) := ∑ i, |u i|

theorem vol_nn (u : S → ℝ) : 0 ≤ vol u := sum_nonneg fun _ _ => abs_nonneg _
theorem vol_ct : Continuous (vol (S := S)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).abs

theorem vol_eq (hu : 0 ≤ u) : vol u = total u :=
  sum_congr rfl fun i _ => abs_of_nonneg (hu i)

@[simp] theorem vol_dist (p : Dist S) : vol (p : S → ℝ) = 1 :=
  (vol_eq (u := p) p.nn).trans (total_dist p)

theorem total_bound (u : S → ℝ) : |total u| ≤ vol u := abs_sum_le_sum_abs _ _

theorem cone_bound (u : S → ℝ) : total (cone u) ≤ vol u :=
  sum_le_sum fun _ _ => max_le (le_abs_self _) (abs_nonneg _)

theorem vol_mul {b : ℝ} (u : S → ℝ) (hv : ∀ i, |v i| ≤ b) :
    vol (u * v) ≤ vol u * b := by
  unfold vol
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

theorem bound_xlog (x : ℝ) : |x * log x| ≤ 1 + |x| ^ 2 := by
  rw [abs_mul, ← Real.log_abs x, show |x| * |log (abs x)| = |abs x * log (abs x)| by rw [abs_mul,abs_abs]]
  rcases (abs_nonneg x).eq_or_lt with h|h
  · simp [← h]
  apply abs_le.mpr
  constructor
  · have hh := Real.log_le_self (inv_nonneg.mpr h.le)
    rw [Real.log_inv] at hh
    have hc := mul_le_mul_of_nonneg_left hh h.le
    rw [mul_inv_cancel₀ h.ne'] at hc
    linarith [sq_nonneg |x|]
  · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_self h.le) h.le]

/-- A uniform quadratic growth bound in the size of the input. -/
def Quad (f : (S → ℝ) → ℝ) (C : ℝ) :=
  ∀ {U : ℝ}, 1 ≤ U → ∀ {v : S → ℝ}, vol v ≤ U → |f v| ≤ C * U^2

structure Growth (f : (S → ℝ) → ℝ) : Prop where
  ct : Continuous f
  quad : ∃ C : ℝ, 0 ≤ C ∧ Quad f C

theorem quad_score : Quad (score (S := S)) 2 := by
  intro U h v hv
  refine (bound_xlog (total v)).trans ?_
  have hl := (total_bound v).trans hv
  nlinarith [abs_nonneg (total v)]

theorem growth_score : Growth (score (S := S)) :=
  ⟨score_ct,2,by norm_num,quad_score⟩

theorem quad_total : Quad (total (S := S)) 1 := by
  intro U h v hv
  exact ((total_bound v).trans hv).trans (by nlinarith)

theorem growth_total : Growth (total (S := S)) :=
  ⟨total_ct,1,zero_le_one,quad_total⟩

theorem growth_coord (i : S) : Growth (fun u : S → ℝ => u i) := by
  refine ⟨continuous_apply i,1,zero_le_one,?_⟩
  intro U h v hv
  have hl : |v i| ≤ vol v := single_le_sum (f := fun j => |v j|)
    (fun j _ => abs_nonneg _) (mem_univ i)
  exact (hl.trans hv).trans (by nlinarith)

theorem quad_weighted (p : Dist S) {f : Dist S → ℝ} {C : ℝ}
    (hn : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) : Quad (weighted p f) C := by
  intro U h v hv
  rw [weighted,abs_mul,abs_of_nonneg (total_nn (cone_nn v)),mul_comm]
  exact mul_le_mul (hf _) (((cone_bound v).trans hv).trans (by nlinarith))
    (total_nn (cone_nn _)) hn

theorem growth_weighted (p : Dist S) {f : Dist S → ℝ} (hf : Continuous f) :
    Growth (weighted p f) := by
  obtain ⟨C,hc,h⟩ := ct_bounded hf
  exact ⟨weighted_ct p hf,C,hc,quad_weighted p hc h⟩

variable {f g : (S → ℝ) → ℝ}

theorem growth_const (c : ℝ) : Growth (fun _ : S → ℝ => c) := by
  refine ⟨continuous_const,|c|,abs_nonneg _,?_⟩
  intro U h _ _
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h)

theorem Growth.add (a : Growth f) (b : Growth g) :
    Growth (fun x => f x + g x) := by
  obtain ⟨C,hc,h⟩ := a.quad
  obtain ⟨D,hd,j⟩ := b.quad
  refine ⟨a.ct.add b.ct, C+D,add_nonneg hc hd,?_⟩
  intro U hU u hu
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h hU hu) (j hU hu))

theorem Growth.left (a : Growth f) (c : ℝ) : Growth (fun x => c * f x) := by
  obtain ⟨C,hc,h⟩ := a.quad
  refine ⟨continuous_const.mul a.ct,|c| * C,mul_nonneg (abs_nonneg _) hc,?_⟩
  intro U hU u hu
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h hU hu) (abs_nonneg _)

theorem Growth.sub (a : Growth f) (b : Growth g) :
    Growth (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add (b.left (-1))

theorem Growth.translated (a : Growth f) (v : S → ℝ) :
    Growth (fun x => f (x * v)) := by
  obtain ⟨C,hc,h⟩ := a.quad
  let b := max 1 (vol v)
  have hb : 1 ≤ b := le_max_left _ _
  refine ⟨a.ct.comp (continuous_id.mul continuous_const),C * b^2,
    mul_nonneg hc (sq_nonneg _),?_⟩
  intro U hU u hu
  rw [mul_assoc,← mul_pow,mul_comm b U]
  apply h (one_le_mul_of_one_le_of_one_le hU hb)
  refine (vol_mul u (v := v) (b := b) fun i => ?_).trans
    (mul_le_mul_of_nonneg_right hu (zero_le_one.trans hb))
  exact (single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _)
    (mem_univ i)).trans (le_max_right _ _)

end
end Selection

