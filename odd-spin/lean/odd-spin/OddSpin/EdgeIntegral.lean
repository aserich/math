module

public import OddSpin.ProbBounds

@[expose] public section
open MeasureTheory
namespace OddSpin.OneStep
open Twist
noncomputable section

/-!
# The edge term of the one-step functional

We defer division by m until the final assembly, both at the site and
at the edge. This removes the lower bound m ≥ 1/2 from the logarithm
estimate. In this file X denotes a group of p draws unless specified.
-/

structure Small (a m : ℝ) : Prop where
  pos : 0 < a
  small : a ≤ 1/8
  interior : 0 < m
  below : m < 1

variable {a m : ℝ}

lemma Small.le_one (h : Small a m) : a ≤ 1 := by linarith [h.small]
lemma Small.le_half (h : Small a m) : a ≤ 1/2 := by linarith [h.small]

lemma Small.scaled (h : Small a m) {x : ℝ} (hx : |x| ≤ 1) : |a*x| ≤ a := by
  rw [abs_mul,abs_of_pos h.pos]
  exact mul_le_of_le_one_right h.pos.le hx

lemma edge_rpow (h : Small a m) {x : ℝ} (hx : |x| ≤ a) :
    (1+x)^m ∈ Set.Icc (1/2 : ℝ) 2 := by
  apply power_mem (by norm_num) (by norm_num) (by norm_num) h.interior.le h.below.le
  constructor <;> linarith [abs_le.mp hx,h.small]

def edgePair (m x b : ℝ) := mix b ((1+x)^m) ((1-x)^m)

lemma edgePair_mem (h : Small a m) {x b : ℝ} (hx : |x| ≤ a) (hb : |b| ≤ 1) :
    edgePair m x b ∈ Set.Icc (1/2 : ℝ) 2 := by
  apply mix_mem hb (edge_rpow h hx)
  rw [sub_eq_add_neg]
  exact edge_rpow h (by rwa [abs_neg])

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable (X : Base Ω S) (t : Tilt Ω S)

def edgePower (a m e : ℝ) (w : Ω) :=
  ∫ s, edgePair m (a*X.spin w s) (e*t.bias w s) ∂X.inner

def edgeDelta (a m : ℝ) (w : Ω) :=
  ∫ s, t.bias w s * oddP m (a*X.spin w s) ∂X.inner

def edgeLog (a m : ℝ) (w : Ω) :=
  (Real.log (edgePower X t a m 1 w) + Real.log (edgePower X t a m (-1) w))/2

def edge (a m : ℝ) := ∫ w, edgeLog X t a m w ∂X.outer

@[fun_prop] lemma edgePower_meas (a m e : ℝ) : Measurable (edgePower X t a m e) := by
  unfold edgePower
  apply meas_int
  unfold edgePair
  fun_prop

lemma edgePower_mem (h : Small a m) {e : ℝ} (he : |e| ≤ 1) (w : Ω) :
    edgePower X t a m e w ∈ Set.Icc (1/2 : ℝ) 2 := by
  apply int_mem
  · unfold edgePair; fun_prop
  · intro s
    apply edgePair_mem h (h.scaled (X.bound w s))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (t.bound w s)

lemma edgeLog_int (h : Small a m) : Integrable (edgeLog X t a m) X.outer := by
  refine int_between (x := Real.log (1/2)) (y := Real.log 2)
    (by unfold edgeLog; fun_prop) fun w => ?_
  have h₁ := log_mem (by norm_num : (0:ℝ) < 1/2)
    (edgePower_mem X t h (e := 1) (by norm_num) w)
  have h₂ := log_mem (by norm_num : (0:ℝ) < 1/2)
    (edgePower_mem X t h (e := -1) (by norm_num) w)
  unfold edgeLog
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

lemma edgeDelta_int (h : Small a m) (w : Ω) :
    Integrable (fun s => t.bias w s * oddP m (a*X.spin w s)) X.inner := by
  refine int_bdd (by unfold oddP; fun_prop) (C := 2) fun s => ?_
  have h₀ := h.scaled (X.bound w s)
  have h₁ := edge_rpow h h₀
  have h₂ := edge_rpow h (x := -(a*X.spin w s)) (by rwa [abs_neg])
  rw [← sub_eq_add_neg] at h₂
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (t.bound w s)).trans
  unfold oddP
  exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩

lemma edgePower_eq (h : Small a m) (e : ℝ) (w : Ω) :
    edgePower X t a m e w = edgePower X 0 a m 1 w + e * edgeDelta X t a m w := by
  have hi : Integrable (fun s => edgePair m (a * X.spin w s)
      (1*(0 : Tilt Ω S).bias w s)) X.inner := by
    refine int_between (y := 2) (x := 1/2) (by unfold edgePair; fun_prop) fun s => ?_
    exact edgePair_mem h (h.scaled (X.bound w s)) (by simp)
  unfold edgePower edgeDelta
  rw [← integral_const_mul, ← integral_add hi ((edgeDelta_int X t h w).const_mul e)]
  apply integral_congr_ae
  filter_upwards with s
  simp only [Tilt.zero_bias,edgePair,mix,oddP]
  ring

lemma edgeGap_point (h : Small a m) (w : Ω) :
    edgeLog X 0 a m w - edgeLog X t a m w =
      edgeGap 1 (edgePower X 0 a m 1 w) (edgeDelta X t a m w) := by
  have hpos (e : ℝ) (he : |e| ≤ 1) : 0 < edgePower X t a m e w :=
    lt_of_lt_of_le (by norm_num) (edgePower_mem X t h he w).1
  have h₁ := hpos 1 (by norm_num)
  have h₂ := hpos (-1) (by norm_num)
  rw [edgePower_eq X t h, one_mul] at h₁
  rw [edgePower_eq X t h, neg_one_mul, ← sub_eq_add_neg] at h₂
  have hz : edgePower X 0 a m (-1) w = edgePower X 0 a m 1 w := by
    simp [edgePower]
  unfold edgeLog
  rw [hz, edgePower_eq X t h 1 w, edgePower_eq X t h (-1) w, one_mul,neg_one_mul,
    ← sub_eq_add_neg, ← edge_identity h₁ h₂]
  ring

variable {p : ℕ} {u κ : ℝ}

theorem edge_residual (hp : Odd p) (h : Small a m)
    (ht : Targeted X t κ (target p m u a)) (w : Fin p → Ω) :
    |edgeDelta (group X p) (grouped t p) a m w| ≤ 2*a^7 := by
  by_cases hw : w ∈ allGood X κ p
  · have h₁ := grouped_moment X t ht hw 0
    have h₃ := grouped_moment X t ht hw 1
    have h₅ := grouped_moment X t ht hw 2
    apply edge_expectation (u := u) hp h.interior h.below h.pos h.le_half
      (g := fun s => (grouped t p).bias w s) (x := fun s => (group X p).spin w s)
      (by fun_prop) (by fun_prop) ((grouped t p).bound w) ((group X p).bound w)
    · exact h₁
    · exact h₃
    · exact h₅.trans (zero_pow hp.pos.ne')
    · exact edgeDelta_int _ _ h w
  · simp only [edgeDelta, grouped_bad X t ht hw, zero_mul,integral_zero, abs_zero]
    have := h.pos
    positivity

/-- The edge estimate uses no input beyond the actual root moment prescription. -/
theorem edge_cost (hp : Odd p) (h : Small a m) (ht : Targeted X t κ (target p m u a)) :
    edge (group X p) 0 a m - edge (group X p) (grouped t p) a m ≤ 32*a^14 := by
  unfold edge
  rw [← integral_sub (edgeLog_int _ _ h) (edgeLog_int _ _ h)]
  apply int_high ((edgeLog_int _ _ h).sub (edgeLog_int _ _ h))
  intro w
  rw [Pi.sub_apply,edgeGap_point _ _ h]
  exact (edge_bound (by norm_num) (edgePower_mem _ _ h (by norm_num) _).1 h.pos h.small
    (edge_residual X t hp h ht w)).2

end
end OddSpin.OneStep
