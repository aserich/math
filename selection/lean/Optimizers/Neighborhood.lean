module
public import Optimizers.Normalize

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable [Nonempty Q] {θ : ℝ}

theorem scale_message (ht : θ ≠ 0) (hc : 0 < factorOf v)
    (hp : ∀ i, 0 < preimage θ v i) : ∃ q, v = factorOf v • message θ q := by
  let d := (Fintype.card Q:ℝ)
  have hd : 0 < d := by unfold d; positivity
  let q : Dist Q := ⟨fun i => preimage θ v i / d,fun i => (div_pos (hp i) hd).le,by
    rw [← Finset.sum_div,preimage_sum θ hc]
    exact div_self hd.ne'⟩
  refine ⟨q,?_⟩
  funext i
  change v i = factorOf v * (1 + θ*(d * (preimage θ v i / d)-1))
  rw [mul_div_cancel₀ _ hd.ne',preimage]
  have hr := hc.ne'
  field_simp
  ring

theorem near_message (ht : θ ≠ 0) :
    ∀ᶠ v in 𝓝 (1:Q → ℝ), 0 < factorOf v ∧ ∃ q, v = factorOf v • message θ q := by
  have he : ContinuousAt (factorOf (Q:=Q)) 1 := (E_vector_ct (Dist.uniform Q)).continuousAt
  have hp : ∀ᶠ v in 𝓝 (1:Q → ℝ), 0 < factorOf v :=
    he.eventually (lt_mem_nhds (show (0:ℝ) < factorOf (1:Q → ℝ) by simp [factor_one]))
  have hi (i : Q) : ∀ᶠ v in 𝓝 (1:Q → ℝ), 0 < preimage θ v i := by
    have hc : ContinuousAt (fun v => preimage θ v i) (1:Q → ℝ) :=
      continuousAt_const.add ((((continuous_apply i).continuousAt.div he
        (by simp [factor_one])).sub continuousAt_const).div_const θ)
    exact hc.eventually (lt_mem_nhds (by simp [preimage,factor_one]))
  filter_upwards [hp,eventually_all.mpr hi] with v hv h
  exact ⟨hv,scale_message ht hv h⟩

theorem message_ext (ht : θ ≠ 0) (hm : Bary p μ) (hn : Bary p ν)
    (he : ∀ q : Dist Q, probe μ (message θ q) = probe ν (message θ q)) : μ = ν := by
  apply probe_ext hm hn
  filter_upwards [near_message (Q:=Q) ht] with v hv
  obtain ⟨hc,q,hq⟩ := hv
  calc
    _ = probe μ (factorOf v • message θ q) := congrArg _ hq
    _ = probe ν (factorOf v • message θ q) := by
      rw [probe_rescale hm hc,probe_rescale hn hc,he]
    _ = _ := congrArg _ hq.symm

end
end Selection.Optimizers
