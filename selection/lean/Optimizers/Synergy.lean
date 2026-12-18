module
public import Optimizers.AtLimit

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

/-- Re-express the derivative on an increasing segment as a single gain. -/
theorem derivative (l : Valid L b) (w : Valid K b) (p : Dist Q)
    {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    RightRate (fun z => cost p (blend L (L+K) z)) x
      (av (update p (blend L (L+K) x)) (gain K)) := by
  have h := l.blend_rate (l.plus w) p hx
  rw [show gain (L+K) = fun v => gain L v + gain K v from rfl, av_add _ l.gain_ct w.gain_ct,
    add_sub_cancel_left] at h
  exact h

omit [Fintype Q] in
theorem on_segment (L K : Rate Q) (x : ℝ) :
    blend L (L+K) x = L + x • K := by
  rw [blend,smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul]

theorem rate_sub {F G : ℝ → ℝ} {x : ℝ} (h : RightRate F x a) (g : RightRate G x b) :
    RightRate (fun y => F y - G y) x (a-b) := by
  unfold RightRate at *
  apply (h.sub g).congr'
  exact Eventually.of_forall (fun s => by ring)

theorem synergy {U : Rate Q} (l : Valid L b) (u : Valid U b) (w : Valid K b)
    (p : Dist Q) :
    cost p (L + K) - cost p L ≤ cost p (L+U+K) - cost p (L+U) := by
  have hu := l.plus u
  have hh := rate_lower zero_le_one ((hu.blend_ct (hu.plus w) p).sub
    (l.blend_ct (l.plus w) p)) (d:=0) (by
      intro x hx
      refine ⟨_,rate_sub (derivative hu w p hx) (derivative l w p hx),sub_nonneg.mpr ?_⟩
      rw [on_segment,on_segment,add_right_comm L U]
      exact ((l.plus (w.scale hx.1)).below_add u p) _ w.gain_convex)
  simp only [Pi.sub_apply,on_segment,one_smul,zero_smul,add_zero,mul_zero] at hh
  linarith

theorem superadditive (l : Valid L b) (u : Valid K b)
    (hw : ∀ i, W i ∈ Set.Icc (0:ℝ) b) (ht : 0 ≤ t) (p : Dist Q) (n : ℕ) [NeZero n] :
    free p n W t K - free p n W t 0 ≤ free p n W t (L + K) - free p n W t L := by
  have h := synergy (graph_valid (V:=Fin n) l.ge hw ht) (l.sites_valid n)
    (u.sites_valid n) (iid p n)
  simp only [free,full,sites_zero,add_zero,sites_add,← add_assoc]
  exact h

end
end Selection.Optimizers
