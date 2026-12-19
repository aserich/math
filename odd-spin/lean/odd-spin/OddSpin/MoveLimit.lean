module
public import OddSpin.EulerTest

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Heat
noncomputable section
open Replica Clock

/-! # The time lemma at a moving maximizer -/

namespace Reference
variable {k : ℕ} (A : Reference k) {X : Type*} {l : Filter X}
  {q : X → ℝ → ℝ} {r : X → ℝ}

theorem zero_limit (hk : 0 < k) (hq : ∀ᶠ a in l, CDF (q a))
    (hr : Tendsto r l (𝓝 0))
    (ht : Tendsto (fun a => cost k A.c (q a)) l (𝓝 (cost k A.c A.star))) :
    Tendsto (fun a => (A.mark (q a)).val) l (𝓝 A.m.val) ∧
    Tendsto (fun a => A.spread (A.ceiling (q a) (r a))) l (𝓝 0) := by
  obtain ⟨h₁,h₂⟩ := A.convergence hk hq ht
  have h₃ : Tendsto (fun a => A.gapToRef (fun t => q a t^k)) l (𝓝 0) := by
    have hh := (h₂.const_mul (k:ℝ)).const_mul A.c
    rw [mul_zero,mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => dist₁_nonneg _ _ A.hc.le) ?_
    filter_upwards [hq] with a ha using A.gap_pow hk ha.toProfile
  refine ⟨h₁, A.spread_to_zero ?_⟩
  have he := (((ht.sub_const (cost k A.c A.star)).const_mul 2).add
    ((h₃.const_mul (4*lip A.c)).mul_const A.c)).add (hr.const_mul 2)
  simpa only [ceiling,sub_self,mul_zero,zero_mul,zero_add] using he

/-- No exceptional subsequence, and no rate hypothesis on the comparison
or time errors. -/
theorem no_plateau (hk : 0 < k) (hq : ∀ᶠ a in l, CDF (q a))
    (hr : Tendsto r l (𝓝 0))
    (ht : Tendsto (fun a => cost k A.c (q a)) l (𝓝 (cost k A.c A.star)))
    (hm : ∀ᶠ a in l, CanMove k A.c (q a) (r a)) :
    ∃ δ : X → ℝ, Tendsto δ l (𝓝 0) ∧
      Tendsto (fun a => (A.mark (q a)).val) l (𝓝 A.m.val) ∧
      ∀ᶠ a in l, 0 ≤ δ a ∧
        ∀ᵐ t ∂unit, |q a t - plateau (A.mark (q a)).val A.q t| ≤ δ a := by
  obtain ⟨h₁,h₂⟩ := A.zero_limit hk hq hr ht
  refine ⟨_,h₂,h₁,?_⟩
  filter_upwards [hq,hm] with a ha hb using
    ⟨A.spread_nn _,A.uniform_bound hk ha hb⟩

end Reference

lemma bias_bound (E : Set ℝ) {g : ℝ → ℝ} {C : ℝ} (h : ∀ t, |g t| ≤ C) :
    |bias E g| ≤ 2*C*mass E := by
  have hb := norm_integral_le_of_norm_le_const (C:=C) (f:=g) (μ:=unit.restrict E)
    (Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le (h t))
  rw [Real.norm_eq_abs,measureReal_restrict_apply_univ] at hb
  have ha := mul_le_mul_of_nonneg_left (avg_bdd (ν:=unit) h) (mass_nn E)
  rw [← abs_of_nonneg (mass_nn E),← abs_mul] at ha
  apply (abs_sub _ _).trans
  simpa only [abs_of_nonneg measureReal_nonneg,mass,two_mul,add_mul,mul_comm C] using add_le_add ha hb

lemma model_transport (E : Set ℝ) {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/2))
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) {q w : ℝ → ℝ} (hq : Profile q) (hw : Profile w) :
    |model k c (reindex (move E h) q) (reindex (move E h) w) - model k c q w| ≤
      (c/2+c+c/(k+1))*(h*mass E) := by
  have hb := (site_lip ((compose (move E h) hw).law 1 c) (hw.law 1 c) hc).trans
    (div_le_div_of_nonneg_right (change_size E hh hw 1 hc) (by norm_num))
  have hd : (∫ t, charge k c (reindex (move E h) q) (reindex (move E h) w) t ∂unit) =
      (∫ t, charge k c q w t ∂unit) + h*bias E (charge k c q w) :=
    change E hh (charge_meas _ _ hq hw) (charge_int _ _ hq hw)
  have he : ∀ t, |charge k c q w t| ≤ c+c/(k+1) := by
    intro t
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg (by positivity : 0 ≤ c/(k+1))]
    exact add_le_add ((mul_le_of_le_one_right (by positivity) (hw.abs t)).trans
      (mul_le_of_le_one_right hc (hq.abs t)))
      (mul_le_of_le_one_right (by positivity) ((hq.powers _).abs _))
  have h' := mul_le_mul_of_nonneg_left (bias_bound E he) hh.1.le
  rw [← abs_of_nonneg hh.1.le,← abs_mul] at h'
  rw [model,model,hd,abs_le]
  rw [abs_le] at hb
  have h'' := abs_le.mp (show |h*bias E (charge k c q w)| ≤ h*(2*(c+c/(k+1))*mass E) by
    simpa only [abs_of_nonneg hh.1.le] using h')
  constructor <;> linarith only [h''.1,h''.2,hb.1,hb.2]

end
end OddSpin.Heat

