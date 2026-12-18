module
public import Cycles.Gibbs
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace Cycles
noncomputable section
open Real Finset Filter Topology

/-- An extensive energy with one conjugate observable and a positive size. -/
structure Ensemble where
  Ω : Type
  [fin : Fintype Ω]
  [ne : Nonempty Ω]
  size : ℝ
  pos : 0 < size
  base : Ω → ℝ
  count : Ω → ℝ
attribute [instance] Ensemble.fin Ensemble.ne

namespace Ensemble
variable (e : Ensemble)

def energy (t : ℝ) (ω : e.Ω) := e.base ω + t * e.count ω
def law (t : ℝ) := gibbs (e.energy t)
def pressure (t : ℝ) := log (partition (e.energy t)) / e.size
def mean (t : ℝ) := (e.law t).E e.count / e.size

theorem support (t s : ℝ) :
    e.pressure t + (s-t) * e.mean t ≤ e.pressure s := by
  unfold pressure mean
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (tangent e.base e.count t s) e.pos.le

theorem convex : ConvexOn ℝ Set.univ e.pressure := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb h
  simp only [smul_eq_mul]
  let z := a*x+b*y
  have h1 := mul_le_mul_of_nonneg_left (e.support z x) ha
  have h2 := mul_le_mul_of_nonneg_left (e.support z y) hb
  have h3 : a * (x-z) + b * (y-z) = 0 := by
    rw [mul_sub, mul_sub]
    change a*x-a*z+(b*y-b*z) = 0
    linear_combination -z * h
  change e.pressure z ≤ _
  calc
    e.pressure z = (a+b) * e.pressure z + (a * (x-z) + b * (y-z)) * e.mean z := by
      rw [h3,h]; ring
    _ ≤ _ := by linarith

variable {F : ℝ → ℝ} (E : ℕ → Ensemble)
  (hF : ∀ t, Tendsto (fun j => (E j).pressure t) atTop (𝓝 (F t)))
include hF

theorem convex_limit : ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb h
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto' (hF _) (((hF x).const_mul a).add ((hF y).const_mul b))
    fun j => (E j).convex.2 hx hy ha hb h

theorem mean_limit {t v : ℝ} (h : HasDerivAt F v t) :
    Tendsto (fun j => (E j).mean t) atTop (𝓝 v) := by
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp h
  have hs (y : ℝ) : Tendsto (fun j => slope (E j).pressure t y) atTop (𝓝 (slope F t y)) := by
    simp only [slope_def_field]
    exact ((hF y).sub (hF t)).div_const _
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨y, hay, hyt⟩ := ((hl.eventually (lt_mem_nhds ha)).and
      (show ∀ᶠ y in 𝓝[<] t, y < t from self_mem_nhdsWithin)).exists
    filter_upwards [(hs y).eventually (lt_mem_nhds hay)] with j hj
    apply lt_of_lt_of_le hj
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hyt)]
    linarith [(E j).support t y]
  · intro a ha
    obtain ⟨y, hya, hty⟩ := ((hr.eventually (gt_mem_nhds ha)).and
      (show ∀ᶠ y in 𝓝[>] t, t < y from self_mem_nhdsWithin)).exists
    filter_upwards [(hs y).eventually (gt_mem_nhds hya)] with j hj
    apply lt_of_le_of_lt _ hj
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hty)]
    linarith [(E j).support t y]
omit hF in
theorem change_measure {t y c : ℝ} (ω : e.Ω)
    (hω : (y-t)*c ≤ (y-t)*(e.count ω/e.size)) :
    e.law t ω ≤ exp (e.size * (e.pressure y - e.pressure t - (y-t)*c)) * e.law y ω := by
  have hp : 0 < e.law t ω := gibbs_pos (e.energy t) ω
  have hq : 0 < e.law y ω := gibbs_pos (e.energy y) ω
  have he := e.pos
  rw [← log_le_log_iff hp (mul_pos (exp_pos _) hq),
    log_mul (exp_pos _).ne' hq.ne', log_exp]
  have fact (x : ℝ) : log (e.law x ω) =
      e.base ω + x * e.count ω - e.size * e.pressure x := by
    have h : e.size * e.pressure x = log (partition (e.energy x)) :=
      mul_div_cancel₀ _ he.ne'
    rw [h]
    have h1 := gibbs_log (e.energy x) ω
    unfold law
    change -_ = _ - (e.base ω + x * e.count ω) at h1
    linarith
  rw [fact, fact]
  rw [← mul_div_assoc, le_div_iff₀ he] at hω
  linarith

open scoped Classical in
def tail (t v ε : ℝ) : ℝ :=
  (e.law t).E (fun ω => if ε ≤ |e.count ω/e.size - v| then 1 else 0)

omit hF in
theorem two_sided {t l r : ℝ} (hl : l < t) (hr : t < r) (v ε : ℝ) :
    e.tail t v ε ≤
      exp (e.size * (e.pressure l - e.pressure t - (l-t)*(v-ε))) +
      exp (e.size * (e.pressure r - e.pressure t - (r-t)*(v+ε))) := by
  let A := exp (e.size * (e.pressure l - e.pressure t - (l-t)*(v-ε)))
  let B := exp (e.size * (e.pressure r - e.pressure t - (r-t)*(v+ε)))
  have a (ω) : 0 ≤ A * e.law l ω := mul_nonneg (exp_pos _).le ((e.law l).nn _)
  have b (ω) : 0 ≤ B * e.law r ω := mul_nonneg (exp_pos _).le ((e.law r).nn _)
  calc
    e.tail t v ε ≤ ∑ ω, (A * e.law l ω + B * e.law r ω) := by
      apply sum_le_sum
      intro ω _
      dsimp only
      split
      next h =>
        rw [mul_one]
        rcases le_abs.mp h with h|h
        · exact le_add_of_nonneg_of_le (a ω)
            (e.change_measure ω (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hr.le)))
        · exact le_add_of_le_of_nonneg
            (e.change_measure ω (mul_le_mul_of_nonpos_left (by linarith) (sub_nonpos.mpr hl.le)))
            (b ω)
      next => rw [mul_zero]; exact add_nonneg (a ω) (b ω)
    _ = A + B := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; simp

theorem concentration {t v : ℝ} (h : HasDerivAt F v t)
    (hn : Tendsto (fun j => (E j).size) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => (E j).tail t v ε) atTop (𝓝 0) := by
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp h
  obtain ⟨l, hlv, hlt⟩ := ((hl.eventually (lt_mem_nhds (show v-ε < v by linarith))).and
      (show ∀ᶠ y in 𝓝[<] t, y < t from self_mem_nhdsWithin)).exists
  obtain ⟨r, hrv, htr⟩ := ((hr.eventually (gt_mem_nhds (show v < v+ε by linarith))).and
      (show ∀ᶠ y in 𝓝[>] t, t < y from self_mem_nhdsWithin)).exists
  change v - ε < slope F t l at hlv
  change slope F t r < v + ε at hrv
  rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hlt)] at hlv
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr htr)] at hrv
  have bound (y c : ℝ) (hy : F y - F t - (y-t)*c < 0) :
      Tendsto (fun j => exp ((E j).size *
        ((E j).pressure y - (E j).pressure t - (y-t)*c))) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    let a := F y - F t - (y-t)*c
    have ha : a < a/2 := by unfold a; linarith
    have h1 := ((hF y).sub (hF t)).sub_const ((y-t)*c)
    refine tendsto_atBot_mono' _ ?_ (hn.atTop_mul_const_of_neg (show a/2 < 0 by unfold a; linarith))
    filter_upwards [h1.eventually (gt_mem_nhds ha)] with j hj
    exact mul_le_mul_of_nonneg_left (le_of_lt hj) (E j).pos.le
  have hh := (bound l (v-ε) (by linarith)).add (bound r (v+ε) (by linarith))
  rw [zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · intro j
    apply Dist.nonneg
    intro x
    split <;> simp
  · exact fun j => (E j).two_sided hlt htr v ε

end Ensemble
end
end Cycles
