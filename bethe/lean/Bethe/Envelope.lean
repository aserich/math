module
public import Bethe.Bracket

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph Filter Topology
open scoped Classical


/-- A one-sided envelope comparison. It needs no differentiability of the maximum.
At a left contact from above we use one maximizing branch. -/
theorem contact_bound {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (h : ContinuousOn f (Set.Icc a b))
    (hf : ∀ s ∈ Set.Icc a b, ∃ (u : ℝ → ℝ) (d : ℝ),
      u s = f s ∧ (∀ r ∈ Set.Icc a b, u r ≤ f r) ∧ HasDerivAt u d s ∧ d ≤ 0) :
    f b ≤ f a := by
  rcases hab.eq_or_lt with h'|h'
  · exact h' ▸ le_rfl
  by_contra! hh
  let ε := (f b-f a)/(2*(b-a))
  have he : 0 < ε := div_pos (sub_pos.mpr hh) (mul_pos (by norm_num) (sub_pos.mpr h'))
  have ht : f a - ε*a < f b - ε*b := by
    have hp : ε * (2*(b-a)) = f b - f a := div_mul_cancel₀ _ (by linarith)
    linarith only [hp,hh]
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    (h.sub (show ContinuousOn (fun x => ε * x) _ by fun_prop))
  have ha : a < s := by
    have hx : f b - ε*b ≤ f s - ε*s := hm (Set.right_mem_Icc.mpr hab)
    exact hs.1.lt_of_ne fun h => by rw [h] at ht; linarith only [ht,hx]
  obtain ⟨u,d,hu,hl,hd,hd'⟩ := hf s hs
  have hdv := hd.sub ((hasDerivAt_id' s).const_mul ε)
  have hn : 0 ≤ d - ε * 1 := by
    apply ge_of_tendsto (hdv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _))
    filter_upwards [Ico_mem_nhdsLT ha] with r hr
    have hri := (show r ∈ Set.Icc a b from ⟨hr.1,hr.2.le.trans hs.2⟩)
    rw [slope_def_field]
    apply div_nonneg_of_nonpos _ (sub_nonpos.mpr hr.2.le)
    exact sub_nonpos.mpr ((sub_le_sub_right (hl r hri) _).trans (by rw [Pi.sub_apply,hu]; exact hm hri))
  linarith

namespace Model
variable {G : Graph} (M : Model G) {s t u : ℝ}

def heated (s : ℝ) (hs : 0 ≤ s) : Model G :=
  ⟨M.c,addField M.b s,M.w,M.hc,fun i => add_nonneg (M.hb i) hs,M.hw⟩

def Pcurve (s : ℝ) := G.P M.c (addField M.b s) M.w
def Bcurve (s : ℝ) := G.Bval M.c (addField M.b s) M.w
def line (x : G.V → ℝ) (s : ℝ) := G.value M.c (addField M.b s) M.w x
def avgSpin (x : G.V → ℝ) := (∑ i, x i) / G.n

theorem heated_field (hs : 0 ≤ s) : (M.heated s hs).AtLeast s :=
  fun i => le_add_of_nonneg_left (M.hb i)

theorem line_eq (x : G.V → ℝ) (s : ℝ) :
    M.line x s = G.value M.c M.b M.w x + s * avgSpin (G:=G) x := by
  have he : G.bulk M.c (addField M.b s) x = G.bulk M.c M.b x + s * ∑ i, x i := by
    rw [bulk,bulk,Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by unfold site addField;ring)
  rw [line,value,he,value,avgSpin];ring

theorem line_diff (x : G.V → ℝ) (s : ℝ) :
    HasDerivAt (M.line x) (avgSpin (G:=G) x) s := by
  rw [show M.line x = _ from funext (M.line_eq x)]
  simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (avgSpin (G:=G) x)).const_add
    (G.value M.c M.b M.w x)

theorem avg_unit {x : G.V → ℝ} (hx : Trial (G:=G) M.c x) : UnitProb (avgSpin (G:=G) x) := by
  have hu (i : G.V) := (hx i).unit M.hc
  refine ⟨div_nonneg (sum_nonneg (fun i _ => (hu i).1)) G.n_pos.le,
    (div_le_one G.n_pos).mpr ?_⟩
  simpa [Graph.n] using (sum_le_sum (s:=univ) fun i _ => (hu i).2)

theorem line_le (hs : 0 ≤ s) {x : G.V → ℝ} (hx : Trial (G:=G) M.c x) : M.line x s ≤ M.Bcurve s :=
  le_B M.hc (M.heated s hs).hb M.hw hx

theorem line_opt (hs : 0 ≤ s) : ∃ x, (M.heated s hs).Optimizer x ∧ M.line x s = M.Bcurve s := by
  obtain ⟨x,hx⟩ := (M.heated _ hs).maximum
  exact ⟨x,hx,hx.2⟩

theorem B_lip (hs : 0 ≤ s) (ht : 0 ≤ t) : M.Bcurve s - M.Bcurve t ≤ |s-t| := by
  obtain ⟨x,hx,he⟩ := M.line_opt hs
  have hh := M.line_le ht hx.1
  rw [← he]
  refine (sub_le_sub_left hh _).trans ?_
  rw [line_eq,line_eq,show ∀ a k : ℝ, a+s*k-(a+t*k)=(s-t)*k by intros;ring]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (M.avg_unit hx.1).1).trans
    (mul_le_of_le_one_right (abs_nonneg _) (M.avg_unit hx.1).2)

theorem B_continuous (ht : 0 ≤ t) (u : ℝ) : ContinuousOn M.Bcurve (Set.Icc t u) := by
  intro a ha
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  refine ⟨ε,hε,fun b hb h => ?_⟩
  rw [Real.dist_eq] at h ⊢
  exact (abs_le.mpr ⟨by
    have hh := M.B_lip (ht.trans ha.1) (ht.trans hb.1)
    rw [abs_sub_comm] at hh
    linarith only [hh],M.B_lip (ht.trans hb.1) (ht.trans ha.1)⟩).trans_lt h

end Model
end
end Bethe
