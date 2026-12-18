module
public import Sockets.Channel

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}
variable [Fintype S] {p q : Dist S} {f g : Dist S → ℝ} {μ ν : Trial S}

theorem Chan.mean_lik (r : Chan L b) (p : Dist S) :
    L (fun v => p.E v) = 1 := by
  rw [r.average p (w := fun i v => v i) continuous_apply]
  simp only [r.coord,p.const]

theorem Chan.information (r : Chan L b) (p : Dist S) :
    gain L p = L (fun v => score ((p : S → ℝ)*v)) := by
  have hc : Continuous (fun v : S → ℝ => p.E v) :=
    Dist.continuous_E continuous_const continuous_apply
  have hs : Continuous (fun v => score ((p : S → ℝ)*v)) :=
    score_ct.comp (continuous_const.mul continuous_id)
  change L (fun v => score ((p : S → ℝ)*v) - p.E v + 1) = _
  rw [r.add (f := fun v => score ((p : S → ℝ)*v) - p.E v) (g := fun _ => 1)
      (hs.sub hc) continuous_const,r.sub hs hc,r.mean_lik,r.mean_const,sub_add_cancel]

@[simp] theorem gain_skip (p : Dist S) : gain skipObs p = 0 := by
  rw [(skip_chan (b := 1) le_rfl).information]
  simp [skipObs,point,score]

theorem wt_ct (p q : Dist S) (hf : Continuous f) :
    Continuous (fun v => weighted p f ((q : S → ℝ)*v)) :=
  (weighted_ct p hf).comp (continuous_const.mul continuous_id)

def out (p : Dist S) (L : Rate S) : Trial S :=
  lawOf p (fun f => L fun v => weighted p f ((p : S → ℝ)*v))

theorem Chan.out_rule (r : Chan L b) (p : Dist S) :
    UnitEval (fun f => L fun v => weighted p f ((p : S → ℝ)*v)) where
  add := by
    intro f g hf hg
    rw [weighted_add]
    exact r.add (wt_ct p p hf) (wt_ct p p hg)
  left := by
    intro c f hf
    rw [weighted_left]
    exact r.left c (wt_ct p p hf)
  mono := by
    intro f g hf hg h
    exact Supports.le r.supp r.toRules (wt_ct p p hf) (wt_ct p p hg)
      fun _ _ => weighted_mono p h _
  one := by
    refine Eq.trans ?_ (r.mean_lik p)
    apply Supports.eq r.supp r.toRules (wt_ct p p continuous_const)
      (Dist.continuous_E continuous_const continuous_apply)
    intro v hv
    rw [weighted_eq p _ (mul_nonneg p.nn (box_nn hv)),mul_one]
    rfl

theorem Chan.out_test (r : Chan L b) (p : Dist S) (hf : Continuous f) :
    av (out p L) f = L fun v => weighted p f ((p : S → ℝ)*v) :=
  av_lawOf p (r.out_rule p) hf

theorem Chan.out_other (r : Chan L b) (p q : Dist S) (hf : Continuous f) :
    av (out p L) f = L fun v => weighted q f ((p : S → ℝ)*v) := by
  rw [r.out_test p hf,funext (weighted_indep p q f)]

theorem Chan.bary (r : Chan L b) (p : Dist S) : Bary p (out p L) := by
  intro i
  rw [r.out_test p (Dist.continuous_apply i)]
  refine Eq.trans ?_ ((r.left (p i) (continuous_apply i)).trans (by rw [r.coord,mul_one]))
  apply Supports.eq r.supp r.toRules (wt_ct p p (Dist.continuous_apply i))
    (continuous_const.mul (continuous_apply i))
  exact fun _ hv => weighted_coord p (mul_nonneg p.nn (box_nn hv)) i

theorem same_gain (h : Same L K) (p : Dist S) : gain L p = gain K p :=
  h.test _ (ridge_ct.comp (continuous_id.prodMk continuous_const))

theorem same_out (r : Chan L a) (s : Chan K b) (h : Same L K) (p : Dist S) :
    out p L = out p K := by
  apply av_ext
  intro f hf
  rw [r.out_test p hf,s.out_test p hf]
  exact h.test _ (wt_ct p p hf)

variable {Z : Type} [TopologicalSpace Z] {G : Z → Rate S} {w : Z → Dist S}

theorem varying_gain (r : Varies G) (hw : Continuous w) :
    Continuous fun z => gain (G z) (w z) :=
  r (f := fun z v => ridge v (w z)) continuous_id
    (ridge_ct.comp (continuous_snd.prodMk (hw.comp continuous_fst)))

theorem varying_out (r : Varies G) (h : ∀ z, Chan (G z) b) (hw : Continuous w) :
    Continuous fun z => out (w z) (G z) := by
  apply law_ct
  intro f hf
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc := r (f := fun z v => weighted (w x) f ((w z : S → ℝ)*v)) continuous_id
    ((weighted_ct _ hf).comp (((continuous_subtype_val.comp hw).comp continuous_fst).mul continuous_snd))
  exact hc.continuousAt.congr_of_eventuallyEq
    (Eventually.of_forall fun z => (h z).out_other _ _ hf)

theorem Chan.out_ct (r : Chan L b) : Continuous fun p => out p L :=
  varying_out (G := fun _ : Dist S => L) (w := id) r.fixed (fun _ => r) continuous_id

end
end Sockets

