module
public import Optimizers.ProbeOrder

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

theorem probe_step [DecidableEq Q] (μ : Trial Q) (j : Q) (l : List Q)
    (hv : ∀ᶠ w in 𝓝 v, w ∈ box Q (1/2) 2) :
    HasDerivAt (fun s => av μ (observeAt l (vary v j s)))
      (factor l.length * av μ (observeAt (j :: l) v)) 0 := by
  let d := fun s p => factor l.length * observeAt (j :: l) (vary v j s) p
  have ht := (vary_ct v j).tendsto 0
  rw [vary_zero] at ht
  have hd : av μ (d 0) = factor l.length * av μ (observeAt (j::l) v) := by
    simp only [d,vary_zero,av_left]
  rw [← hd]
  refine average_deriv μ ((ht.eventually hv).mono fun _ h => obs_ct l h) ?_
    ((ht.eventually hv).mono fun u hu p => point_step p j l u hu)
  have hc : Continuous fun z : ℝ × Dist Q => z.2.E (vary v j z.1) :=
    Dist.continuous_E continuous_snd fun i =>
      (continuous_apply i).comp ((vary_ct _ _).comp continuous_fst)
  filter_upwards [ht.eventually hv] with u hu p
  have hp := (show (0:ℝ) < 1/2 by norm_num).trans_le (p.bounds hu).1
  exact continuousAt_const.mul (((mono_ct (j::l)).comp continuous_snd).continuousAt.mul
    ((jet_ct (j::l).length hp).comp (f:=fun z : ℝ × Dist Q => z.2.E (vary v j z.1)) hc.continuousAt))

theorem all_orders (h : ∀ᶠ v in 𝓝 (1:Q → ℝ), probe μ v = probe ν v) (l : List Q) :
    ∀ᶠ v in 𝓝 (1:Q → ℝ), av μ (observeAt l v) = av ν (observeAt l v) := by
  classical
  induction l with
  | nil =>
    filter_upwards [h] with v hv
    rw [show observeAt ([]:List Q) v = ridge v by
      funext p
      simp only [observeAt,monoTest,List.map_nil,List.prod_nil,List.length_nil,jet,one_mul]; rfl]
    exact hv
  | cons j l ih =>
    filter_upwards [ih.eventually_nhds,(near_box (Q:=Q) (by norm_num : (1:ℝ)/2 < 1)
      (by norm_num : (1:ℝ) < 2)).eventually_nhds] with v hv hb
    have hc := (vary_ct v j).tendsto 0
    rw [vary_zero] at hc
    exact mul_left_cancel₀ (factor_ne l.length) (((probe_step μ j l hb).congr_of_eventuallyEq
      (EventuallyEq.symm (hc.eventually hv))).unique (probe_step ν j l hb))

theorem probe_ext (hm : Bary p μ) (hn : Bary p ν)
    (h : ∀ᶠ v in 𝓝 (1:Q → ℝ), probe μ v = probe ν v) : μ = ν := by
  apply moments_determine
  intro l
  match l with
  | [] => exact (av_const μ 1).trans (av_const ν 1).symm
  | [i] =>
    rw [show monoTest [i] = fun x : Dist Q => x i by funext x; simp [monoTest]]
    exact (hm i).trans (hn i).symm
  | i::j::l =>
    have he := (all_orders h (i::j::l)).self_of_nhds
    have ho (p : Dist Q) : p.E 1 = 1 := p.const 1
    rw [show observeAt (i::j::l) 1 = monoTest (i::j::l) by
      funext p; simp only [observeAt,List.length_cons,jet,ho,inv_one,one_pow,mul_one]] at he
    exact he


theorem best_bary (hw : ∀ i, W i ∈ Set.Icc (0:ℝ) b)
    (hb : 1 ≤ b) (ht : 0 ≤ T) (h : Best p W T opt μ) : Bary p μ :=
  ((fixed_iff hw hb ht).2 h.1).1

def Chosen (p : Dist Q) (W : Config Q k → ℝ) (t a b opt : ℝ) (μ : Trial Q) :=
  Best p W t opt μ ∧ ∀ ν, Best p W t opt ν → Dominates a b ν μ

theorem distinguished (H : Window W a b) (ha : a < 1) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (ho : Optimum p W T 0 opt) :
    ∃! μ, Chosen p W T a b opt μ := by
  obtain ⟨μ,hm⟩ := common H hk ht ho
  refine ⟨μ,hm,fun ν hn => probe_ext (best_bary H.bound H.one ht hn.1)
    (best_bary H.bound H.one ht hm.1) ?_⟩
  filter_upwards [near_box (Q:=Q) ha ((show (1:ℝ)<2 by norm_num).trans_le H.high)] with v hv
  exact le_antisymm (hm.2 _ hn.1 v hv) (hn.2 _ hm.1 v hv)
end
end Selection.Optimizers
