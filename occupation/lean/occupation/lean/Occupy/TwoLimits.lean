module
public import Occupy.Normalized

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L h : ℕ} {e : Wire A}
open scoped Classical

theorem normalized_close (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ X in large r s d,
      av (avoid h X) (fun e => |normalized h X e -
        likelihood d (r+s) h L (counts h L e)|) < ε := by
  let c := exp (drift d (r+s) h)
  let q := noRate d (r+s) h
  have hq : 0 < q := exp_pos _
  have hx : Tendsto (fun L : ℕ => h+L) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => Nat.le_add_left _ _) tendsto_id
  have hg := ((((budget_limit P sub).comp hx).const_sub
    (secondLimit r s d)).div_const q).sqrt.const_mul c
  rw [sub_self,zero_div,sqrt_zero,mul_zero] at hg
  have ht := (((tiltMass_limit P h).const_mul c).const_sub 1).abs
  rw [show c * exp (-drift d (r+s) h) = 1 by rw [exp_neg];exact mul_inv_cancel₀ (exp_pos _).ne',
    sub_self,abs_zero] at ht
  filter_upwards [hg.eventually (gt_mem_nhds hε)] with L hL
  have hm := ht.add (((gapSq_limit P sub (h+L)).div (avoid_limit P h) hq.ne').sqrt.const_mul c)
  rw [zero_add] at hm
  filter_upwards [hm.eventually (gt_mem_nhds hL),
    (tiltMass_limit P h).eventually (lt_mem_nhds (exp_pos _)),many_avoid P h] with X he hu hv
  exact lt_of_le_of_lt (normalized_distance hu hv L) he

theorem limits_agree {B : Type} {l : Filter B} [l.NeBot] (u : ℕ → ℝ) (v : B → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ x in l, dist (v x) (u m) < ε) :
    ∃ z, Tendsto u atTop (𝓝 z) ∧ Tendsto v l (𝓝 z) := by
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h _ (half_pos hε))
    refine ⟨N,fun m hm n hn => ?_⟩
    obtain ⟨x,hx,hy⟩ := ((hN m hm).and (hN n hn)).exists
    rw [dist_comm] at hx
    exact (dist_triangle _ (v x) _).trans_lt (by linarith)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z,hz,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨m,hm,hu⟩ := ((h _ (half_pos hε)).and (Metric.tendsto_nhds.mp hz _ (half_pos hε))).exists
  filter_upwards [hm] with x hx
  exact (dist_triangle _ (u m) _).trans_lt (by linarith)
end
end Occupy
