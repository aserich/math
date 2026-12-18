module
public import OnePool.Lists

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

variable {A R : Type} [Fintype A] [Fintype R] {V : A → ℕ} {K : R → ℕ}
namespace Counts
variable {C : Counts V K} {F : ℕ → Counts V K} {L : A → Rate Bool}

def siteOf (K : R → ℕ) (H : Rate Bool) (n : ℕ) (t : Selection.Dist R × Belief) :=
  out fair (H ⋆ₛ copies (pick t.1 (fun r => send (K r-1) t.2)) n)

theorem site_ct {H : Rate Bool} (h : Chan H 2) (K : R → ℕ) (n : ℕ) :
    Continuous (siteOf K H n) := by
  let G (t : Selection.Dist R × Belief) := pick t.1 (fun r => send (K r-1) t.2)
  have hc : Varies G := by
    intro Z _ a f ha hf
    exact Selection.Dist.continuous_E ha.fst fun r => send_var _ ha.snd hf
  have hh : Varies fun t => copies (G t) n :=
    stack_var (G:=fun t (_ : Fin n) => G t) fun _ => hc
  have hv : Varies (fun t => H ⋆ₛ copies (G t) n) := both_var (G:=fun _ : Selection.Dist R × Belief => H) (H:=fun t => copies (G t) n) h.fixed hh
  have hm (t) : Chan (G t) 2 := pick_channel _ (by norm_num) fun _ => send_chan _ _
  exact varying_out (G:=fun t => H ⋆ₛ copies (G t) n)
    hv (fun t => h.both (stack_chan (by norm_num) fun _ => hm t)) continuous_const

namespace Approaches
theorem mean (hc : C.Approaches F) :
    Tendsto (fun n => (F n).mean) atTop (𝓝 C.mean) :=
  tendsto_finsetSum _ fun i _ => (hc.1 i).mul_const _

theorem edges (hc : C.Approaches F) :
    Tendsto (fun n => (F n).edge) atTop (𝓝 C.edge) :=
  tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun r =>
    ((hc.2 r).mul_const _).div hc.mean C.pos.ne')

theorem bethe (hc : C.Approaches F) (hL : ∀ a, Chan (L a) 2)
    {x : ℕ → Belief} {u : Belief} (hx : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun n => (F n).data.bethe L (x n)) atTop (𝓝 (C.data.bethe L u)) := by
  unfold Scheme.bethe Scheme.sites Scheme.adjust Selection.Dist.E
  apply Tendsto.add
  · apply tendsto_finsetSum
    intro a _
    have ht := (((av_ct entropy_ct).comp (site_ct (hL a) K (V a))).tendsto
      (C.edge,u)).comp (hc.edges.prodMk_nhds hx)
    simp only [Function.comp_def] at ht
    exact (hc.1 a).mul ht
  · apply hc.mean.mul
    apply tendsto_finsetSum
    intro r _
    refine (((Selection.Dist.continuous_apply r).continuousAt.tendsto.comp hc.edges).mul ?_)
    apply Tendsto.div_const
    have hc' (j) : Tendsto (fun n => parityEntropy (x n) j) atTop (𝓝 (parityEntropy u j)) :=
      tendsto_const_nhds.sub (((cost_ct j).tendsto _).comp hx)
    exact ((hc' _).const_mul _).sub ((hc' _).const_mul _)

theorem tests (hc : C.Approaches F) (hL : ∀ a, Chan (L a) 2)
    {x : ℕ → Belief} {u : Belief} (hx : Tendsto x atTop (𝓝 u))
    {f : Bias → ℝ} (hf : Continuous f) :
    Tendsto (fun n => av ((F n).data.B L (x n)) f) atTop (𝓝 (av (C.data.B L u) f)) := by
  simp only [Scheme.B,lawSum_av _ _ _ hf, Selection.Dist.E]
  apply tendsto_finsetSum
  intro a _
  have ht := (((av_ct hf).comp (site_ct (hL a) K (V a-1))).tendsto
    (C.edge,u)).comp (hc.edges.prodMk_nhds hx)
  simp only [Function.comp_def] at ht
  exact (((hc.1 a).mul_const (V a:ℝ)).div hc.mean C.pos.ne').mul ht

theorem along (hc : C.Approaches F) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    C.Approaches (F ∘ r) := ⟨fun a => (hc.1 a).comp hr, fun i => (hc.2 i).comp hr⟩
end Approaches
end Counts
end Codes.Density
