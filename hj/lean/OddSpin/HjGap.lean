module

public import OddSpin.HjPhysical
public import OddSpin.HjComparison
public import OddSpin.HjQuadratic

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

variable {Q Ω : Type*} [TopologicalSpace Q] [MeasurableSpace Ω] {P : Measure Ω}
variable {b : ℝ} {D : Projection Q} {f : ℝ → Q → ℝ} {N : ℕ}

def C (b : ℝ) := priorLog b-2+rho b*log 2

def first (b : ℝ) : Coeff := ⟨1,0,0,C b-b^2,by norm_num,le_rfl,by norm_num,
  le_rfl,by norm_num⟩
def second (b : ℝ) : Coeff := ⟨0,1,0,C b,le_rfl,by norm_num,by norm_num,
  le_rfl,by norm_num⟩

def restart (b : ℝ) (hb : Small b) : Coeff := ⟨1/2,1/2,3/4*b,
  C b + 3/4 - b^2/2 + (3/4*b)^2/2,by norm_num,by norm_num,by norm_num,
  by linarith [hb.pos],by linarith [hb.unit]⟩

theorem restart_eq (hb : Small b) (x y z : ℝ) :
    (restart b hb).layer b 0 x y z =
    ((first b).layer b (3/4) x y z + (second b).layer b (3/4) x y z)/2 := by
  unfold Coeff.layer first second restart
  simp only
  ring

theorem endpoint_eq (hb : Small b) :
    (restart b hb).layer b (1/4) 0 0 0 =
       priorLog b-1+rho b*log 2-b^2/64 := by
  unfold Coeff.layer restart cross C
  simp only
  ring

/-- At time zero, restriction to the third axis, and separately to e₁ and e₂.
    The first inequality uses Jensen on the unquenched levels. -/
structure Initial (b : ℝ) (D : Projection Q) (f : ℝ → Q → ℝ) : Prop where
  third : ∀ q, f 0 q ≤ priorLog b + g (D.z q)
  left : ∀ q, f 0 q ≤ priorLog b - (2+b^2)/rho b + log 2 + D.x q/rho b
  right : ∀ q, f 0 q ≤ priorLog b - 2/rho b + log 2 + D.y q/rho b

theorem start (hb : Small b) (h0 : Initial b D f) (q : Q) :
    f 0 q ≤ (first b).layer b 0 (D.x q) (D.y q) (D.z q) ∧
    f 0 q ≤ (second b).layer b 0 (D.x q) (D.y q) (D.z q) := by
  have hh : f 0 q ≤ priorLog b + (D.z q)^2 :=
    (h0.third q).trans (by linarith [gaussian_quadratic (D.zp q)])
  have h := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb.rho_one)
  have he := mul_nonneg hb.rho_pos.le (sq_nonneg (D.z q))
  have hl := mul_le_mul_of_nonneg_left (h0.left q) hb.rho_pos.le
  have hr := mul_le_mul_of_nonneg_left (h0.right q) hb.rho_pos.le
  have hne := hb.rho_pos.ne'
  rw [mul_add,mul_add,mul_sub,mul_div_cancel₀ _ hne,mul_div_cancel₀ _ hne] at hl hr
  norm_num [Coeff.layer,first,second,C]
  constructor <;> linarith

theorem prediction (hb : Small b) (hf : Subsolution b D f)
    (h0 : Initial b D f) (q : Q) (hx : D.x q = 0) (hy : D.y q = 0) (hz : D.z q = 0) :
    f 1 q ≤ priorLog b-1+rho b*log 2-b^2/64 := by
  have ht (p : Q) :
      f (3/4) p ≤ (restart b hb).layer b 0 (D.x p) (D.y p) (D.z p) := by
    have hl := evolve hb hf (first b) le_rfl (by norm_num)
      (fun p => (start hb h0 p).1) (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num) p
    have hr := evolve hb hf (second b) le_rfl (by norm_num)
      (fun p => (start hb h0 p).2) (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num) p
    rw [zero_add] at hl hr
    rw [restart_eq]
    linarith
  have h := evolve hb hf (restart b hb) (by norm_num) (by norm_num) ht
    (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num) q
  rwa [show (3:ℝ)/4+1/4=1 by norm_num,hx,hy,hz,endpoint_eq] at h

theorem slack (hb : Small b) : rho b*log 2 + b^2/100 + b^2/256 ≤ b^2/64 := by
  have h := mul_le_mul_of_nonneg_left hb.bound (sq_nonneg b)
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)) hb.rho_pos.le
  have hr := hb.rho_tiny
  unfold rate at hr
  linarith [sq_nonneg b]

/-- Every size and every grid. The input structures display the exact
    conditional laws, test property and time-zero inequalities that are needed. -/
theorem finite_gap [IsProbabilityMeasure P] (hb : Small b) (hf : Subsolution b D f)
    (h0 : Initial b D f) (q : Q) (hx : D.x q = 0) (hy : D.y q = 0) (hz : D.z q = 0)
    (hN : 0 < N) (G : Blocks N P) :
    f 1 q + b^2/100 ≤ physical b G := by
  linarith [prediction hb hf h0 q hx hy hz,slack hb,physical_bound hb hN G]

theorem strict_limits {F p : ℕ → ℝ} {a c : ℝ} (hb : Small b)
    (hP : Tendsto p atTop (𝓝 a)) (hF : Tendsto F atTop (𝓝 c))
    (h : ∀ n : ℕ, 0 < n → p n + b^2/100 ≤ F n) : a < c := by
  have hh : a + b^2/100 ≤ c :=
    le_of_tendsto_of_tendsto (hP.add_const _) hF ((eventually_gt_atTop 0).mono h)
  linarith [sq_pos_of_pos hb.pos]

end
end OddSpin.HJ

