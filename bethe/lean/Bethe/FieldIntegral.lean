module
public import Bethe.Envelope

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph Filter Topology
open scoped Classical


variable {G : Graph} (M : Model G) {x : G.V → ℝ} {s t W U a b : ℝ} {R : ℕ}

theorem Pcurve_diff (s : ℝ) : HasDerivAt M.Pcurve (M.moment 0 s / G.n) s := by
  have hh := ((M.logZ_diff 0 s).sub_const (∑ e, log (1+M.w e))).div_const G.n
  simp only [tiltZ,zero_mul,show scaleW (G:=G) M.w 0 = M.w by funext e;simp [scaleW]] at hh
  exact hh

theorem moment_means (hs : 0 ≤ s) :
    M.moment 0 s = ∑ i, (M.heated s hs).plusMean i univ ∅ := by
  have hh : M.heat 0 s = (M.heated s hs).law univ ∅ := by
    rw [law_free];apply Dist.ext;intro A
    simp only [heat,fk,zero_mul,show scaleW (G:=G) M.w 0 = M.w by funext e;simp [scaleW]]
    rfl
  rw [moment,hh]
  unfold tiltScore
  simp only [zero_mul,zero_add,Dist.sum]
  rfl

@[simp] theorem Pcurve_zero : M.Pcurve 0 = M.pressure := by
  rw [Pcurve,show addField (G:=G) M.b 0 = M.b by funext i;simp [addField]]
  rfl

@[simp] theorem Bcurve_zero : M.Bcurve 0 = M.bethe := by
  rw [Bcurve,show addField (G:=G) M.b 0 = M.b by funext i;simp [addField]]
  rfl

theorem Pcurve_lower (hs : 0 ≤ s) : M.pressure ≤ M.Pcurve s :=
  div_le_div_of_nonneg_right (sub_le_sub_right
    (log_le_log (Z_pos M.hc _ M.hw) (Z_mono M.hc M.hw (fun _ => le_add_of_nonneg_right hs) le_rfl)) _)
    G.n_pos.le

theorem large_field (hc : M.c ≤ 1) (hs : 0 ≤ s) :
    M.Pcurve s - M.Bcurve s ≤ exp (-s) := by
  have hi (i : G.V) :
      log (exp (addField (G:=G) M.b s i)+M.c) ≤ addField (G:=G) M.b s i + exp (-s) := by
    rw [log_add_exp _ M.hc]
    have hb : 0 < 1+M.c*exp (-(addField (G:=G) M.b s i)) := by have := M.hc;positivity
    have h := (mul_le_of_le_one_left (exp_pos (-(addField (G:=G) M.b s i))).le hc).trans
      (exp_le_exp.mpr (neg_le_neg (M.heated_field hs i)))
    linarith only [h,log_le_sub_one_of_pos hb]
  have hh := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun i _ => hi i) G.n_pos.le
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ G.n_pos.ne'] at hh
  exact sub_le_iff_le_add'.mpr (((P_independent M.hc (M.heated s hs).hb M.hw).trans hh).trans
    (add_le_add_left (B_floor M.hc (M.heated s hs).hb M.hw) _))

theorem field_compare (ht : 0 ≤ t) (hu : t ≤ U)
    (hx : ∀ s, ∀ hs : s ∈ Set.Icc t U, ∀ x, (M.heated s (ht.trans hs.1)).Optimizer x →
      avgSpin (G:=G) x ≤ M.moment 0 s/G.n + a + b*exp (-s)) :
    M.Bcurve U - M.Pcurve U - a*U + b*exp (-U) ≤
    M.Bcurve t - M.Pcurve t - a*t + b*exp (-t) := by
  let f (r : ℝ) := M.Bcurve r - M.Pcurve r - a*r + b*exp (-r)
  have hp : Continuous M.Pcurve := continuous_iff_continuousAt.mpr
    fun s => (M.Pcurve_diff s).continuousAt
  have h : ContinuousOn f (Set.Icc t U) :=
    (((M.B_continuous ht U).sub hp.continuousOn).sub (by fun_prop)).add (by fun_prop)
  apply contact_bound hu f h
  intro s hs
  obtain ⟨x,hx',he⟩ := M.line_opt (ht.trans hs.1)
  refine ⟨fun r => M.line x r - M.Pcurve r - a*r + b*exp (-r),
    avgSpin (G:=G) x - M.moment 0 s/G.n - a + b*(exp (-s)*(-1)),by dsimp [f];rw [he],?_,?_,?_⟩
  · exact fun r hr => add_le_add_left (sub_le_sub_right
      (sub_le_sub_right (M.line_le (ht.trans hr.1) hx'.1) _) _) _
  · have hh := (((M.line_diff x s).sub (M.Pcurve_diff s)).sub
      ((hasDerivAt_id' s).const_mul a)).add ((hasDerivAt_id' s).neg.exp.const_mul b)
    rw [mul_one] at hh; exact hh
  linarith only [hx s hs x hx']

theorem integrated (hc : M.c ≤ 1) (hW : 0 ≤ W) (hw : M.Capped W)
    (ht : 0 < t) (ht' : t ≤ 1) (hU : t ≤ U) (hr : 0 < R) :
    M.pressure - M.bethe ≤ t + exp (-U) + spread M.c W t (R-1)*U + G.badN R / G.n := by
  have h := M.field_compare (a:=spread M.c W t (R-1)) (b:=G.badN R/G.n) ht.le hU
    (fun s hs _ hx => by
      rw [M.moment_means (ht.le.trans hs.1)]
      exact mean_bracket hc hW hw ht ht' hs.1 (M.heated_field (ht.le.trans hs.1)) hx hr)
  have hb := M.B_lip ht.le le_rfl
  rw [Bcurve_zero,sub_zero,abs_of_pos ht] at hb
  have hn := div_nonneg (G.badN_nn R) G.n_pos.le
  linarith only [h,hb,M.Pcurve_lower ht.le,M.large_field hc (ht.le.trans hU),
    mul_nonneg hn (exp_pos (-U)).le,mul_le_of_le_one_right hn (exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)),
    mul_pos (spread_pos M.c hW ht (R-1)) ht]

end
end Bethe.Model
