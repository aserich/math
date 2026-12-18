module
public import Bethe.GWDrift

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} {D : Data W} [D.Positive] (B : Branch D)

variable {p q t s : ℝ} {N i j : ℕ} {u v : B.V}

omit [D.Positive] in
theorem forget :
    MeasurePreserving (fun a : B.Link => (a.1,a.2.1.1,a.2.2)) B.edges B.joint :=
  (MeasurePreserving.id B.ν).prod ((measurePreserving_fst (μ:=D.weights)
    (ν:=Labels.unitLaw)).prod (MeasurePreserving.id B.ν))

theorem glued_limit {x y : ℕ → ℝ} {a : ℝ} (hy : Tendsto y atTop (𝓝 a))
    (h : Tendsto (fun n => min |x n-y n| 1) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 a) := by
  have ha : Tendsto (fun n => |x n - y n|) atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [h.eventually (gt_mem_nhds one_pos)] with n hn
    exact min_eq_left (le_of_lt ((min_lt_iff.mp hn).resolve_right (lt_irrefl _)))
  have hb : Tendsto (fun n => x n - y n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact ha
  simpa only [zero_add,sub_add_cancel] using hb.add hy

def actual (c : ℝ) := B.tree.msg c (B.tree.selector c)

theorem half_limit (hc : 0 < c) (N : ℕ) :
    ∃ F : B.H → ℝ, Measurable F ∧ ∀ᵐ a ∂B.edges,
      B.small N (a.1,a.2.1.1,a.2.2) → F a.1 = B.observe (B.actual c) a := by
  obtain ⟨p,q,hq,hp,hd,ht⟩ := B.clock.windows B.regular hc B.bounded B.finite N
  let f (n : ℕ) := B.cost c N (p n) (q n)
  have he (n : ℕ) : (∫ z, f n z ∂B.joint) ≤ bias n / D.mean := by
    obtain ⟨ha,hb,hc'⟩ := hq n
    have hu := hd n
    erw [B.drift hc ha hb hc' N] at hu
    apply (le_div_iff₀ D.positive).mpr
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
    rw [mul_comm _ D.mean,mul_left_comm]
    exact hu
  have hm (n) : Measurable (f n) := B.mcost hc N _ _
  have hx (n z) : UnitProb (f n z) := B.cost_unit ..
  have hj : ∀ᵐ z ∂B.joint, Tendsto (fun n => f n z) atTop (𝓝 0) :=
    ae_small hm (fun n => int_bound (hm n) (L:=1) (fun z =>
      (abs_of_nonneg (hx n z).1).trans_le (hx n z).2))
      (fun n z => (hx n z).1) (bias_sum.div_const D.mean) he
  refine ⟨fun h => limsup (fun n => B.alone c N (q n) h) atTop,
    Measurable.limsup (fun n => B.malone hc N (q n)),?_⟩
  have hv := B.to_edges (P:=fun v i => Tendsto
    (fun n => (B.cut N (p n)).message c W v i) atTop (𝓝 (B.actual c v i))) ht
  filter_upwards [B.forget.quasiMeasurePreserving.ae hj,hv,B.positive] with a ha hh ht' hs
  have hl : Tendsto (fun n => B.received c N (p n) (a.1,a.2.1.1,a.2.2)) atTop
      (𝓝 (B.observe (B.actual c) a)) := by
    refine hh.congr' ?_
    filter_upwards [hp.eventually (gt_mem_nhds ht')] with n hn
    exact B.same_message hn.le ((hq n).2.1.le.trans (hq n).2.2) c N a.2.1.1 a.1 a.2.2
  simp only [f,cost,ite_eq_left hs] at ha
  exact (glued_limit hl ha).limsup_eq

/-- Endogeneity at the optimizer. At incidence-almost every edge, the
outgoing message is a measurable function of its own half, even with
unbounded degrees of finite mean. -/
theorem one_side (hc : 0 < c) :
    ∃ F : B.H → ℝ, Measurable F ∧ (∀ h, 0 ≤ F h) ∧ ∀ᵐ a ∂B.edges,
      B.observe (B.actual c) a = F a.1 := by
  choose F hm he using B.half_limit hc
  refine ⟨fun h => max 0 (limsup (fun n => F n h) atTop),
    measurable_const.max (Measurable.limsup hm),fun _ => le_max_left ..,?_⟩
  have hn := B.to_edges (P:=fun v i => 0 ≤ B.actual c v i)
    ((selector_greatest hc B.bounded).bp hc B.bounded).nonneg
  filter_upwards [ae_all_iff.mpr he,hn] with a ha h
  have ht : Tendsto (fun n => F n a.1) atTop (𝓝 (B.observe (B.actual c) a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (B.site a.1).1,eventually_ge_atTop (B.site a.2.2).1]
      with n h₁ h₂
    exact (ha n ⟨h₁,h₂⟩).symm
  rw [ht.limsup_eq]
  exact (max_eq_right h).symm

end
end Bethe.GW.Branch
