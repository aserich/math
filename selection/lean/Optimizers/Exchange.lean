module
public import Optimizers.Rename

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

theorem image_value (e : Equiv.Perm Q) (p : Dist Q) (i : Q) :
    p.image e i = p (e.symm i) := by
  classical
  rw [Dist.image_indicator]
  simp [← Equiv.eq_symm_apply]

variable [Nonempty Q]

def rotated (μ : Trial Q) (e : Equiv.Perm Q) :=
  lawOf (Dist.uniform Q) (push (av μ) fun x => x.image e)

theorem rotated_average (μ : Trial Q) (e : Equiv.Perm Q)
    {f : Dist Q → ℝ} (hf : Continuous f) :
    av (rotated μ e) f = av μ (fun x => f (x.image e)) := by
  have hh := (av_mean μ).map (Dist.image_ct e)
  exact av_lawOf _ (UnitEval.of_rules hh.toRules hh.pos hh.unit) hf

theorem rotated_bary (hm : Bary (Dist.uniform Q) μ) (e : Equiv.Perm Q) :
    Bary (Dist.uniform Q) (rotated μ e) := by
  intro i
  rw [rotated_average _ _ (Dist.continuous_apply i)]
  simp only [image_value,hm _]
  rfl

theorem rotated_probe (μ : Trial Q) (e : Equiv.Perm Q) (v : Q → ℝ) :
    probe (rotated μ e) v = probe μ (v ∘ e) := by
  rw [probe,rotated_average _ _ (ridge_p v)]
  simp only [probe,ridge,Dist.image_E,Function.comp_def]
  rfl

theorem invariant (H : Window W a b) (ha : a < 1) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (h : Exchangeable W) (ho : Optimum (Dist.uniform Q) W T 0 opt)
    (hm : Chosen (Dist.uniform Q) W T a b opt μ) (e : Equiv.Perm Q) :
    rotated μ e = μ := by
  have he := best_bary H.bound H.one ht hm.1
  refine probe_ext (rotated_bary he e) he ?_
  filter_upwards [near_box (Q:=Q) ha ((show (1:ℝ) < 2 by norm_num).trans_le H.high)] with v hv
  exact (rotated_probe μ e _).trans (probe_orbit_eq H hk ht h ho hm e hv)

end
end Selection.Optimizers
