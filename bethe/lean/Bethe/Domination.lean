module
public import Bethe.Recovery

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {D : ℕ → ℕ} {X : ℕ → T.V → ℝ}


theorem ae_small {A : Type} [MeasurableSpace A] {μ : Measure A}
    {F : ℕ → A → ℝ} (hm : ∀ n, Measurable (F n)) (hi : ∀ n, Integrable (F n) μ)
    (hn : ∀ n v, 0 ≤ F n v) {a : ℕ → ℝ} (ha : Summable a)
    (h : ∀ n, (∫ v, F n v ∂μ) ≤ a n) :
    ∀ᵐ v ∂μ, Tendsto (fun n => F n v) atTop (𝓝 0) := by
  let f (n : ℕ) (v : A) := ENNReal.ofReal (F n v)
  have hf (n : ℕ) : Measurable (f n) := (hm n).ennreal_ofReal
  have ht : (∫⁻ v, ∑' n, f n v ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r:=∑' n, a n)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => (integral_nonneg (μ:=μ) (hn n)).trans (h n)) ha]
    refine tsum_le_tsum fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))]
    exact ENNReal.ofReal_le_ofReal (h n)
  filter_upwards [ae_lt_top (Measurable.tsum hf) ht] with v hv
  have hs := ENNReal.summable_toReal hv.ne
  simpa only [f,ENNReal.toReal_ofReal (hn _ v)] using hs.tendsto_atTop_zero

namespace Recovery

theorem defect (H : T.Recovery c D X) (hc : 0 < c) (hW : T.Bounded W)
    (hy : T.Wins c y) (n : ℕ) :
    (∫ v, (X n ⊔ y) v - X n v ∂T.μ) ≤ 2*bias n := by
  have hx := H.trial n
  have hs := (hx.cut (D n)).sort (hy.1.cut _) hc (T.cut_bounded hW _) (T.cut_cap _).finite
  have hm := (((hx.minimum hy.1).cut (D n)).le hc (T.cut_bounded hW _) (T.cut_cap _).finite).trans
    (H.sched.gap n)
  have ht := ((((hx.maximum hy.1).field (bias_pos n).le).cut (D n)).le hc
    (tilted_bounded hW n (D n)) (T.tilted_cap n (D n)).finite).trans (H.near n)
  unfold tilted at ht
  rw [(hx.maximum hy.1).cut_field hc hW,hx.cut_field hc hW] at ht
  rw [integral_sub ((hx.maximum hy.1).integrable hc) (hx.integrable hc)]
  change T.rootMean (X n ⊔ y) - T.rootMean (X n) ≤ _
  apply le_of_mul_le_mul_left _ (bias_pos n)
  linarith! only [ht,hy.2 (D n),hm,hs]

theorem vanishes (H : T.Recovery c D X) (hc : 0 < c) (hW : T.Bounded W)
    (hy : T.Wins c y) :
    ∀ᵐ v ∂T.μ, Tendsto (fun n => (X n ⊔ y) v - X n v) atTop (𝓝 0) :=
  ae_small (F:=fun n v => (X n ⊔ y) v - X n v)
    (fun n => ((H.trial n).maximum hy.1).meas.sub (H.trial n).meas)
    (fun n => (((H.trial n).maximum hy.1).integrable hc).sub ((H.trial n).integrable hc))
    (fun n v => sub_nonneg.mpr (le_sup_left (a:=X n v) (b:=y v)))
    (bias_sum.mul_left 2) (H.defect hc hW hy)

theorem greatest (H : T.Recovery c D X) (hc : 0 < c) (hW : T.Bounded W) :
    T.Greatest c (upper (T:=T) X) := by
  refine ⟨H.wins hc hW,fun y hy => ?_⟩
  filter_upwards [H.vanishes hc hW hy] with v hv
  have hh := (tops_lim H.trial v).add hv
  rw [add_zero] at hh
  refine ge_of_tendsto hh (Eventually.of_forall fun n => ?_)
  have h := below_tops H.trial n v
  have h' : y v ≤ (X n ⊔ y) v := le_sup_right
  linarith only [h,h']

theorem converges (H : T.Recovery c D X) (hc : 0 < c) (hW : T.Bounded W) :
    ∀ᵐ v ∂T.μ, Tendsto (fun n => X n v) atTop (𝓝 (upper (T:=T) X v)) := by
  filter_upwards [H.vanishes hc hW (H.wins hc hW)] with v hv
  have hl := (tendsto_const_nhds (x:=upper (T:=T) X v)).sub hv
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl (tops_lim H.trial v)
    (fun n => ?_) (fun n => below_tops H.trial n v)
  have h : upper (T:=T) X v ≤ (X n ⊔ upper (T:=T) X) v := le_sup_right
  linarith only [h]

theorem tends_to_greatest (H : T.Recovery c D X) (hc : 0 < c) (hW : T.Bounded W)
    (hx : T.Greatest c x) : ∀ᵐ v ∂T.μ, Tendsto (fun n => X n v) atTop (𝓝 (x v)) := by
  filter_upwards [H.converges hc hW,(H.greatest hc hW).unique hx] with v hv e
  rwa [← e]

end Recovery
end
end Bethe.Tree
