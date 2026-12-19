module
public import OddSpin.Unshift
public import OddSpin.Supporting

@[expose] public section
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
namespace OddSpin.Join
noncomputable section
variable {F G : Counts → ℝ} {B : ℝ} {r s : Rates} {d e : ℝ≥0} {p : Counts}


/-! # A uniform strictness test for limits of stars

If a sequence of endpoint tangent deficits tends to zero, its
single-entry Gram gaps tend to zero. Neither the branching numbers
nor the support size of the individual stars enter this estimate. -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {R : Counts → E} {t C v : ℝ}

lemma axes_cost (hb : ∀ n, |F n| ≤ 2) (a : ℝ≥0) :
    (a:ℝ)*(F left - F right - 12*a) ≤ |shift (a,0) F 0 - shift (0,a) F 0| := by
  have hx := shift_singleton hb (a,0) (p := left) (by norm_num [size,left])
  have hy := shift_singleton hb (0,a) (p := right) (by norm_num [size,right])
  rw [unit_mass_left, NNReal.coe_zero, add_zero] at hx
  rw [unit_mass_right, NNReal.coe_zero, zero_add] at hy
  have hp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr a.coe_nonneg)
  have ht := mul_nonneg (sub_nonneg.mpr hp) a.coe_nonneg
  have hq : F left - F right ≤ 4 := by linarith [(abs_le.mp (hb left)).2,(abs_le.mp (hb right)).1]
  refine le_trans ?_ (le_abs_self _)
  linarith only [(abs_le.mp hx).1,(abs_le.mp hy).2,
    mul_le_mul_of_nonneg_right hq ht,rate_error a.coe_nonneg]

def pathCost (d : ℝ≥0) (t : ℝ) := invCost ((d/2)*(1-t).toNNReal,0)
def deficit (F : Counts → ℝ) (d : ℝ≥0) (v : ℝ) :=
  site F d 0 + v - site F d 1

lemma Joining.uniform (h : Joining F R C) (hb : ∀ n, |diff F n| ≤ 2)
    (d : ℝ≥0) (h₀ : ∀ s ∈ Icc (0:ℝ) 1, site F d s ≤ site F d 0 + s*v)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (d/2:ℝ)*t*(diff F left - diff F right - 12*(d/2*t)) ≤
      pathCost d t * (2*Real.sqrt (t*deficit F d v)) := by
  let r : Rates := ((d/2)*(1-t).toNNReal,0)
  let a := d/2*t.toNNReal
  have hs : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hx : r+(a,0) = rates (d/2) 0 := by
    ext <;> simp [r,a,rates,Real.coe_toNNReal _ ht.1,
      Real.coe_toNNReal _ (sub_nonneg.mpr ht.2)]
    ring
  have hy : r+(0,a) = rates (d/2) t := by simp [r,a,rates]
  have he : (a:ℝ) = d/2*t := by simp [a,Real.coe_toNNReal _ ht.1]
  have hp := (axes_cost hb a).trans (h.control hb r (a,0) (0,a) 0)
  rw [he,hx,hy] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (by norm_num : (0:ℝ) ≤ 2)) (by unfold invCost; positivity))
  have hu := secant_le (h.concave d) hs (right_mem_Icc.mpr zero_le_one) zero_lt_one ht.1 ht.2
  have ht' := h₀ ((0+t)/2) (by constructor <;> linarith [ht.1,ht.2])
  apply Real.le_sqrt_of_sq_le
  rw [←h.midpoint d hs ht,deficit]
  linarith

lemma no_discrepancy {G H : ℕ → ℝ} (hd : 0 < (d:ℝ))
    (hh : Tendsto H atTop (𝓝 0))
    (hg : ∀ n t, t ∈ Icc (0:ℝ) 1 →
      (d/2:ℝ)*t*(G n - 12*(d/2*t)) ≤ pathCost d t * (2*Real.sqrt (t*H n)))
    (hn : ∀ n, 0 ≤ G n) : Tendsto G atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hn n),?_⟩
  intro ε hε
  let t := min 1 (ε/(12*d))
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by unfold t; positivity,min_le_left ..⟩
  have h₁ : 12*(d/2*t) ≤ ε/2 := by
    have he : t ≤ ε/(12*d) := min_le_right ..
    rw [le_div_iff₀ (by positivity)] at he
    linarith
  have h₂ : 0 < (d/2:ℝ)*t := by unfold t; positivity
  have hp : Tendsto (fun n => pathCost d t * (2*Real.sqrt (t*H n))) atTop (𝓝 0) := by
    simpa using (((hh.const_mul t).sqrt.const_mul 2).const_mul (pathCost d t))
  filter_upwards [hp.eventually (gt_mem_nhds (mul_pos h₂ (half_pos hε)))] with n h
  linarith [(lt_of_mul_lt_mul_left ((hg n _ ht).trans_lt h) h₂.le)]


end
end OddSpin.Join
