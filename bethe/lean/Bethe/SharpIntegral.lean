module
public import Bethe.SharpScale
public import Bethe.SharpUpper

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph Gain Filter Topology
open scoped Classical
variable {G : Graph} {a b t s D U W : ℝ} {R k : ℕ}

def payment (a D s : ℝ) := a/D / (1+D*s)

theorem payment_diff (a : ℝ) (hd : 0 < D) (hs : 0 ≤ s) :
    HasDerivAt (payment a D) (-(a / (1+D*s)^2)) s := by
  have H : HasDerivAt (fun r => 1+D*r) D s := by
    simpa using (((hasDerivAt_id' s).const_mul D).const_add 1)
  have he := (hasDerivAt_const s (a/D)).div H (by dsimp; positivity)
  convert he using 1
  · rfl
  field_simp; ring

def improvedC (c W : ℝ) := 5 + major c W

namespace Model
variable (M : Model G)

theorem rational_compare (hd : 0 < D) (ht : 0 ≤ t) (hu : t ≤ U)
    (hx : ∀ s, ∀ hs : s ∈ Set.Icc t U, ∀ x, (M.heated s (ht.trans hs.1)).Optimizer x →
      avgSpin (G:=G) x ≤ M.moment 0 s/G.n + a/(1+D*s)^2 + b*exp (-s)) :
    M.Bcurve U - M.Pcurve U + payment a D U + b*exp (-U) ≤
    M.Bcurve t - M.Pcurve t + payment a D t + b*exp (-t) := by
  let f (r : ℝ) := M.Bcurve r - M.Pcurve r + payment a D r + b*exp (-r)
  have hp : Continuous M.Pcurve := continuous_iff_continuousAt.mpr
    fun s => (M.Pcurve_diff s).continuousAt
  have ha : ContinuousOn (payment a D) (Set.Icc t U) :=
    fun _ hs => (payment_diff a hd (ht.trans hs.1)).continuousAt.continuousWithinAt
  have h : ContinuousOn f (Set.Icc t U) :=
    (((M.B_continuous ht U).sub hp.continuousOn).add ha).add (by fun_prop)
  apply contact_bound hu f h
  intro s hs
  obtain ⟨x,hx',he⟩ := M.line_opt (ht.trans hs.1)
  refine ⟨fun r => M.line x r - M.Pcurve r + payment a D r + b*exp (-r),
    avgSpin (G:=G) x - M.moment 0 s/G.n + -(a/(1+D*s)^2) + b*(exp (-s)*(-1)),
    by dsimp [f];rw [he],?_,?_,?_⟩
  · exact fun r hr => add_le_add_left (add_le_add_left
      (sub_le_sub_right (M.line_le (ht.trans hr.1) hx'.1) _) _) _
  · exact (((M.line_diff x s).sub (M.Pcurve_diff s)).add
      (payment_diff a hd (ht.trans hs.1))).add ((hasDerivAt_id' s).neg.exp.const_mul b)
  linarith only [hx s hs x hx']

set_option maxHeartbeats 800000 in
theorem sharp_free (hc : M.c ≤ 1) (hW : 0 ≤ W) (hw : M.Capped W) (hr : 0 < R) :
    M.pressure - M.bethe ≤ improvedC M.c W * (1/Gain.scale M.c R + G.badN R/G.n) := by
  let D := Gain.scale M.c R
  let a := major M.c W
  have hd : 0 < D := scale_pos M.c hr
  have ha : 0 ≤ a := by unfold a major; positivity
  have ht : 0 < 1/D := by positivity
  have h1 : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hu : 1/D ≤ (R:ℝ) := ((div_le_one hd).mpr (scale_range M.c hr).1).trans h1
  have h := M.rational_compare (a:=a) (b:=G.badN R/G.n) hd ht.le hu
    (fun s hs _ hx => by
      obtain ⟨t,σ,hp,hp',hps,hσ,hσ',hsq,hcu,hscale⟩ := Gain.choose M.c hr (ht.trans_le hs.1) hs.2
      rw [M.moment_means (ht.le.trans hs.1)]
      exact (sharp_mean (M:=M.heated s (ht.le.trans hs.1)) hc hW hw hp hp' hσ hsq hcu hps
        (M.heated_field (ht.le.trans hs.1)) hx hr).trans (add_le_add
          (add_le_add le_rfl (major_bound M.c hW hr hσ hσ' hscale (ht.trans_le hs.1))) le_rfl))
  have hb := M.B_lip ht.le le_rfl
  rw [Bcurve_zero,sub_zero,abs_of_pos ht] at hb
  have hn := div_nonneg (G.badN_nn R) G.n_pos.le
  have hp : exp (-(R:ℝ)) ≤ 4*(1/D) := by
    rw [exp_neg,← mul_div_assoc,inv_le_iff_one_le_mul₀ (exp_pos _),div_mul_eq_mul_div,le_div_iff₀ hd]
    have hh := pow_le_pow_left₀ (show 0 ≤ (R:ℝ)/2+1 by positivity) (add_one_le_exp ((R:ℝ)/2)) 2
    rw [sq (exp _),← exp_add,add_halves] at hh
    have hb' : D ≤ (R:ℝ)^2 := (scale_range M.c hr).2
    linarith only [hh,hb',h1]
  have h2 : 0 ≤ payment a D R := by unfold payment;positivity
  have h3 : payment a D (1/D) ≤ a*(1/D) := by
    unfold payment
    rw [← mul_div_assoc a 1 D,mul_one,div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  change M.pressure - M.bethe ≤ (5 + a)*(1/D+_)
  linarith only [h,hb,M.Pcurve_lower ht.le,M.large_field hc (Nat.cast_nonneg R : (0:ℝ) ≤ R),
    mul_nonneg hn (exp_pos (-(R:ℝ))).le,mul_le_of_le_one_right hn
      (exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)),hp,h2,h3,hn,mul_nonneg ha hn]

theorem sharp_free_girth (hc : M.c ≤ 1) (hW : 0 ≤ W) (hw : M.Capped W)
    (hk : 3 ≤ k) (hg : G.GirthAtLeast k) :
    M.pressure - M.bethe ≤ 49 * improvedC M.c W * (1/Gain.scale M.c k) := by
  have ha : 0 ≤ major M.c W := by unfold major;positivity
  have hb : 1 ≤ improvedC M.c W := by unfold improvedC;linarith
  have hk0 : 0 < k := by omega
  have hd := scale_pos M.c hk0
  rcases hk.eq_or_lt with h|h
  · refine (M.gap_one hc).trans ?_
    rw [← mul_div_assoc,le_div_iff₀ hd]
    have hh := (scale_range M.c hk0).2
    rw [← h] at hh ⊢
    push_cast at hh ⊢
    linarith
  let r := k/4
  have hr : 0 < r := by unfold r;omega
  have hi := M.sharp_free hc hW hw hr
  rw [hg.bad_zero (by unfold r;omega : 2*r+1 < k),zero_div,add_zero] at hi
  have hu : 1 / Gain.scale M.c r ≤ 49*(1/Gain.scale M.c k) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (scale_pos M.c hr) hd]
    linarith only [scale_ratio M.c hr (show k ≤ 7*r by unfold r;omega)]
  exact hi.trans ((mul_le_mul_of_nonneg_left hu (zero_le_one.trans hb)).trans_eq (by ring))

end Model
end
end Bethe
