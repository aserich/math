module
public import OnePool.DegreeLaw

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Scheme
variable {A R : Type} [Fintype A] [Fintype R]
variable (P : Scheme A R) (L : A → Rate Bool)

def posteriorValue (z : A → Belief) (x : Belief) :=
  (P.α.E (fun a => av (z a) (fun u =>
    remaining u (copies (P.feed x) (P.v a)))) + P.adjust x) / log 2

def optimum (z : A → Belief) := sSup (P.posteriorValue z '' Set.univ)

theorem at_posterior (hL : ∀ a, Chan (L a) 2) (x) :
    P.posteriorValue (fun i => out fair (L i)) x = P.bethe L x / log 2 := by
  rw [posteriorValue,bethe,sites]
  exact congrArg (fun q => (q + P.adjust x) / log 2)
    (P.α.eq fun a => ((hL a).tower (P.repeats x (P.v a)) fair entropy_ct).symm)

theorem posterior_ct : Continuous ↿(P.posteriorValue) := by
  have ha : Continuous P.adjust := by
    have hc : Continuous (P.bethe (fun _ => skipObs)) :=
      P.bethe_ct _ (fun _ => skip_chan (by norm_num))
    have hr : Continuous (P.sites (fun _ => skipObs)) := by
      refine Selection.Dist.continuous_E continuous_const fun a => ?_
      exact (av_ct entropy_ct).comp (varying_out
        (G:=fun x => P.root (fun _ => skipObs) x a)
        (P.node_var _ (fun _ => skip_chan (by norm_num)) a)
        (fun x => P.node_chan _ (fun _ => skip_chan (by norm_num)) x a) continuous_const)
    change Continuous (fun x => P.adjust x)
    simpa only [Pi.sub_def,bethe,add_sub_cancel_left] using hc.sub hr
  change Continuous (fun t : (A → Belief) × Belief => P.posteriorValue t.1 t.2)
  unfold posteriorValue
  refine Continuous.div_const (Continuous.add
    (Selection.Dist.continuous_E continuous_const fun a => ?_)
    (ha.comp continuous_snd)) _
  apply av_vary ((continuous_apply a).comp continuous_fst)
  let G := fun z : ((A → Belief) × Belief) × Bias => copies (P.feed z.1.2) (P.v a)
  have hv : Varies G := fun hf hh =>
    P.feeds_var (P.v a) (continuous_snd.comp (continuous_fst.comp hf)) hh
  exact (av_ct entropy_ct).comp (varying_out hv (fun z => P.repeats z.1.2 (P.v a)) continuous_snd)

theorem optimum_ct : Continuous P.optimum :=
  isCompact_univ.continuous_sSup P.posterior_ct

/-- Weak continuity of the input posterior laws is sufficient even at
a point of non-uniqueness. No differentiability or common alphabet is used. -/
theorem noise_continuity {T : Type} [TopologicalSpace T] {I : Set T}
    (W : T → A → Rate Bool) (hw : ∀ t ∈ I, ∀ i, Chan (W t i) 2)
    (hc : ∀ i, ContinuousOn (fun t => out fair (W t i)) I)
    {E : T → ℝ} (att : ∀ t ∈ I, ∃ x, E t = P.bethe (W t) x / log 2 ∧
        ∀ y, P.bethe (W t) y / log 2 ≤ E t) :
    ContinuousOn E I := by
  have h := P.optimum_ct.comp_continuousOn (continuousOn_pi.mpr hc)
  refine h.congr fun t ht => Eq.symm (IsGreatest.csSup_eq ?_)
  obtain ⟨x,hx,hm⟩ := att t ht
  constructor
  · exact ⟨x,Set.mem_univ _,(P.at_posterior _ (hw t ht) x).trans hx.symm⟩
  rintro _ ⟨y,_,rfl⟩
  exact (P.at_posterior _ (hw t ht) y).trans_le (hm y)
end Scheme
end Codes.Density
