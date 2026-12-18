module
public import Dilute.Estimates

@[expose] public section
namespace Selection.Dilute
open Real Finset MeasureTheory Filter Topology
noncomputable section

/-- Divergence from a fair coin of a sign with mean x, in nats. -/
def binary (x : ℝ) := (phi (1+x) + phi (1-x))/2
def tilt (x : ℝ) := (log (1+x) - log (1-x))/2

theorem binary_ct : Continuous binary :=
  ((phi_ct.comp (continuous_const.add continuous_id)).add
    (phi_ct.comp (continuous_const.sub continuous_id))).div_const 2

theorem binary_abs (x : ℝ) : binary |x| = binary x := by
  rcases _root_.le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  simp [binary,sub_eq_add_neg,add_comm]

variable {x a : ℝ}
theorem dbinary (h : x ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt binary (tilt x) x := by
  have I := hasDerivAt_id' x
  have h₁ : 0 < 1+x := by linarith [h.1]
  have h₂ : 0 < 1-x := by linarith [h.2]
  have s := (((dphi h₁).comp x (I.const_add 1)).add
    ((dphi h₂).comp x (I.const_sub 1))).div_const (2:ℝ)
  rw [show (log (1+x) * 1 + log (1-x) * (-1))/2 = tilt x by unfold tilt;ring] at s
  exact s

theorem dtilt (h : x ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt tilt (1/(1-x^2)) x := by
  have I := hasDerivAt_id' x
  have h₁ : 0 < 1+x := by linarith [h.1]
  have h₂ : 0 < 1-x := by linarith [h.2]
  have s := (((I.const_add 1).log h₁.ne').sub
    ((I.const_sub 1).log h₂.ne')).div_const (2:ℝ)
  have he : (1/(1+x) - -1/(1-x))/2 = 1/(1-x^2) := by
    rw [show 1-x^2 = (1+x)*(1-x) by ring]
    field_simp
    ring
  rw [he] at s
  exact s

theorem scaled (ha : a ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    a*x ∈ Set.Ico (0:ℝ) 1 :=
  ⟨mul_nonneg ha.1 hx.1,(mul_le_of_le_one_left hx.1 ha.2).trans_lt hx.2⟩

theorem tilt_scale (ha : a ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    tilt (a*x) ≤ a*tilt x := by
  let f := fun t => a*tilt t - tilt (a*t)
  have D (y : ℝ) (hy : y ∈ Set.Ico (0:ℝ) 1) :
      HasDerivAt f (a*(1/(1-y^2)) - 1/(1-(a*y)^2)*a) y := by
    have d := ((dtilt hy).const_mul a).sub
      ((dtilt (scaled ha hy)).comp y ((hasDerivAt_id' y).const_mul a))
    rw [mul_one] at d
    exact d
  have m : f 0 ≤ f x := by
    refine rise (f:=f) hx.1 ?_ ?_
    · exact fun y hy => (D y ⟨hy.1,hy.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
    intro y hy
    refine ⟨_,D y ⟨hy.1.le,hy.2.trans hx.2⟩,sub_nonneg.mpr ?_⟩
    rw [mul_comm _ a]
    have h₁ := hy.2.trans hx.2
    have h₂ := mul_le_of_le_one_left hy.1.le ha.2
    apply mul_le_mul_of_nonneg_left _ ha.1
    exact one_div_le_one_div_of_le (by nlinarith [hy.1])
      (by nlinarith [mul_nonneg ha.1 hy.1.le])
  simpa [f,tilt] using m

theorem binary_scale (ha : |a| ≤ 1) (hx : |x| ≤ 1) :
    binary (a*x) ≤ a^2 * binary x := by
  rw [← binary_abs (a*x), abs_mul,← binary_abs x,← sq_abs a]
  have a0 : |a| ∈ Set.Icc (0:ℝ) 1 := ⟨abs_nonneg _,ha⟩
  let f := fun t => |a|^2 * binary t - binary (|a| * t)
  have m : f 0 ≤ f |x| := by
    refine rise (f:=f) (abs_nonneg x) ?_ ?_
    · exact ((continuous_const.mul binary_ct).sub
        (binary_ct.comp (continuous_const.mul continuous_id))).continuousOn
    intro y hy
    have h : y ∈ Set.Ico (0:ℝ) 1 := ⟨hy.1.le,hy.2.trans_le hx⟩
    refine ⟨_,((dbinary h).const_mul (|a|^2)).sub
        ((dbinary (scaled a0 h)).comp y ((hasDerivAt_id' y).const_mul |a|)),?_⟩
    linarith [mul_le_mul_of_nonneg_left (tilt_scale a0 h) a0.1]
  have z : f 0 = 0 := by norm_num [f,binary,phi]
  rw [z] at m
  exact sub_nonneg.mp m

end
end Selection.Dilute
