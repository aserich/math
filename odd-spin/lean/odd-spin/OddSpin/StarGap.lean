module

public import OddSpin.Quenched

@[expose] public section
open MeasureTheory
namespace OddSpin.OneStep
open Twist
noncomputable section

/-! Curvature on the four sign choices, uniformly in all other clauses. -/

lemma scaled_gap {A B C D W : ℝ} (hW : 0 < W) (hA : 0 < A)
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hs : A+B+C+D ≤ 16*W) :
    (cross A B C D / W)^2 / 32 ≤ fourGap A B C D := by
  have he : cross (A/W) (B/W) (C/W) (D/W) = cross A B C D / W := by
    unfold cross; ring
  have hi : A/W+B/W+C/W+D/W ≤ 16 := by
    rw [← add_div,← add_div,← add_div,div_le_iff₀ hW]; exact hs
  have hl := fourGap_lower (div_pos hA hW) (div_pos hB hW) (div_pos hC hW) (div_pos hD hW) hi
  rw [he] at hl
  refine hl.trans_eq ?_
  unfold fourGap
  rw [← add_div, ← add_div, ← add_div, div_right_comm _ W (4:ℝ),
    Real.log_div (by positivity) hW.ne',Real.log_div hA.ne' hW.ne',
    Real.log_div hB.ne' hW.ne',Real.log_div hC.ne' hW.ne',Real.log_div hD.ne' hW.ne']
  ring

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable (X : Base Ω S) (t : Tilt Ω S)
variable {n p : ℕ} {a m u η κ : ℝ}

def scaledCross (a m : ℝ) (i j : Ω) (w : Fin n → Ω) :=
  cross (reduced X t a m 1 1 i j w) (reduced X t a m 1 (-1) i j w)
      (reduced X t a m (-1) 1 i j w) (reduced X t a m (-1) (-1) i j w) / mass X a m w

theorem point_gap (h : Small a m) (i j : Ω) (w : Fin n → Ω) :
    scaledCross X t a m i j w ^ 2 / 32 ≤ quenched X 0 a m i j w - quenched X t a m i j w := by
  have hp : |(1:ℝ)| ≤ 1 := by norm_num
  have hn : |(-1:ℝ)| ≤ 1 := by norm_num
  have hh := fun {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) =>
    (lower_pos _).trans_le (reduced_mem X t h he hf i j w).1
  have hi := fun {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) =>
    reduced_high X t h he hf i j w
  have hl := fun {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) =>
    logTerm_le X t h he hf i j w
  apply (scaled_gap (mass_pos X h w) (hh hp hp) (hh hp hn) (hh hn hp) (hh hn hn)
    (by linarith [hi hp hp,hi hp hn,hi hn hp,hi hn hn,mass_pos X h w])).trans
  rw [quenched_zero, ← reduced_avg X t h, quenched, fourGap]
  unfold avg4
  exact sub_le_sub (le_refl _) (by linarith [hl hp hp,hl hp hn,hl hn hp,hl hn hn])

lemma quenched_le (h : Small a m) (i j : Ω) (w : Fin n → Ω) :
    quenched X t a m i j w ≤ quenched X 0 a m i j w :=
  sub_nonneg.mp (le_trans (by positivity) (point_gap X t h i j w))

/-- Uniform cost of one good pair, before multiplying by its probability. -/
theorem good_gap (hp : 1 ≤ p) (h : Small a m) (hu : 0 < u)
    (hu' : u ≤ 1) (hη : 0 < η) (hm : η ≤ m) (hm' : m ≤ 1-η)
    (hsmall : 2*1546 * a^((2:ℝ)/p) ≤ lead p η u)
    (ht : Targeted X t κ (target p m u a))
    {i j : Fin (p-1) → Ω} (hi : i ∈ allGood X κ (p-1)) (hj : j ∈ allGood X κ (p-1))
    (w : Fin n → Fin (p-1) → Ω) :
    sizePair p η u a ^ 2 / 32 ≤ quenched (group X (p-1)) 0 a m i j w -
      quenched (group X (p-1)) (grouped t (p-1)) a m i j w := by
  apply le_trans _ (point_gap _ (grouped t (p-1)) h i j w)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀
  · have := lead_pos hη hu p
    have := h.pos
    unfold sizePair
    positivity
  · rw [scaledCross,le_div_iff₀ (mass_pos _ h w)]
    exact reduced_low _ _ h (fun _ hz => pair_gain X t hp h hz hu hu' hη hm hm' hsmall ht hi hj) w

/-- The first two environments, followed by n independent others. -/
def env (X : Base Ω S) (n : ℕ) :=
  (X.outer.prod X.outer).prod (Measure.pi (fun _ : Fin n => X.outer))
instance (n : ℕ) : IsProbabilityMeasure (env X n) := by unfold env; infer_instance

def localLog (a m : ℝ) (n : ℕ) (b : (Ω × Ω) × (Fin n → Ω)) :=
  quenched X t a m b.1.1 b.1.2 b.2

lemma localLog_int (h : Small a m) (n : ℕ) : Integrable (localLog X t a m n) (env X n) :=
  int_between (by unfold localLog; fun_prop) fun _ => quenched_mem X t h _ _ _

/-- Unnormalised site log value (multiply by 1/m at the end).
A spin average with no clause or a single clause equals one. -/
def atDegree (a m : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n+2 => ∫ w, localLog X t a m n w ∂env X n

lemma degree_bounds (h : Small a m) (n : ℕ) :
    |atDegree X t a m n| ≤ n * Real.log 2 := by
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  match n with
  | 0 => simp [atDegree]
  | 1 => simpa [atDegree] using hl
  | n+2 =>
    have hi := localLog_int X t h n
    have hh (w : (Ω × Ω) × (Fin n → Ω)) :
        localLog X t a m n w ∈ Set.Icc (Real.log (lower (n+1))) (Real.log (upper (n+1))) :=
      quenched_mem X t h _ _ _
    have h₁ := int_low hi (fun w => (hh w).1)
    have h₂ := int_high hi (fun w => (hh w).2)
    rw [lower,Real.log_pow,one_div,Real.log_inv] at h₁
    rw [upper,Real.log_pow] at h₂
    rw [atDegree,abs_le]
    push_cast at *
    constructor <;> linarith

lemma degree_le (h : Small a m) (n : ℕ) :
    atDegree X t a m n ≤ atDegree X 0 a m n := by
  match n with
  | 0 | 1 => exact le_rfl
  | n+2 =>
    exact integral_mono (localLog_int X t h n) (localLog_int X 0 h n)
      fun _ => quenched_le X t h _ _ _

/-- The probability cost is independent of n. -/
theorem degree_gain (hp : 1 ≤ p) (h : Small a m) (hu : 0 < u) (hu' : u ≤ 1)
    (hη : 0 < η) (hm : η ≤ m) (hm' : m ≤ 1-η)
    (hsmall : 2*1546 * a^((2:ℝ)/p) ≤ lead p η u)
    (ht : Targeted X t κ (target p m u a))
    (hgood : η ≤ X.outer.real (good X κ)) (n : ℕ) :
    η^(2*(p-1)) * (sizePair p η u a ^ 2 / 32) ≤
      atDegree (group X (p-1)) 0 a m (n+2) -
      atDegree (group X (p-1)) (grouped t (p-1)) a m (n+2) := by
  let Y := group X (p-1)
  let U := allGood X κ (p-1)
  have hU := allGood_meas X κ (p-1)
  have hpr : η^(2*(p-1)) ≤ (env Y n).real ((U ×ˢ U) ×ˢ Set.univ) := by
    simp only [env, Measure.real, Measure.prod_prod, measure_univ, mul_one,
      ENNReal.toReal_mul]
    change _ ≤ Y.outer.real U * Y.outer.real U
    rw [← sq, mul_comm 2,pow_mul]
    have hc : Y.outer.real U = (X.outer.real (good X κ))^(p-1) := allGood_prob X κ _
    rw [hc]
    gcongr
  rw [atDegree,atDegree,← integral_sub (localLog_int _ _ h n) (localLog_int _ _ h n)]
  refine good_integral ((localLog_int _ _ h n).sub (localLog_int _ _ h n))
    (fun _ => sub_nonneg.mpr (quenched_le _ _ h _ _ _)) ((hU.prod hU).prod MeasurableSet.univ)
    hpr (by positivity) ?_
  intro w hw
  exact good_gap X t hp h hu hu' hη hm hm' hsmall ht hw.1.1 hw.1.2 w.2

end
end OddSpin.OneStep
