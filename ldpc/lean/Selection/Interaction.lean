module
public import Selection.Messages

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {W : (Fin k → Q) → ℝ}
  {a b t : ℝ} {μ ν : Trial Q} {p q r : Dist Q}
  {u : Fin k → Dist Q} {i j : Fin k}

theorem c_gap {v w : Q → ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    CTest (fun p => a * ridge v p + b * ridge w p - ridge (a • v + b • w) p) := by
  refine ⟨((continuous_const.mul (ridge_p v)).add
    (continuous_const.mul (ridge_p w))).sub (ridge_p _),?_⟩
  intro p q r s t hs ht hd hm
  simp only [ridge,E_comb]
  simp only [hm.average]
  exact gap_mix ha hb he (p.nonneg hv) (p.nonneg hw) (q.nonneg hv) (q.nonneg hw) hs ht hd

theorem av_gap (μ : Trial Q) (v w : Q → ℝ) (a b : ℝ) :
    av μ (fun p => a * ridge v p + b * ridge w p - ridge (a • v + b • w) p) =
      a * probe μ v + b * probe μ w - probe μ (a • v + b • w) := by
  have hp : Continuous fun p => a * ridge v p := continuous_const.mul (ridge_p v)
  have hq : Continuous fun p => b * ridge w p := continuous_const.mul (ridge_p w)
  rw [av_sub μ (f := fun p => a * ridge v p + b * ridge w p)
    (hp.add hq) (ridge_p _),av_add μ hp hq,av_left,av_left]
  rfl

theorem Below.probe_convex (h : Below μ ν) :
    ConeTest (fun v => probe ν v - probe μ v) := by
  refine ⟨(probe_ct ν).sub (probe_ct μ),convex_Ici _,?_⟩
  intro v hv w hw a b ha hb he
  have hh := h _ (c_gap (v := v) (w := w) hv hw ha hb he)
  rw [av_gap,av_gap] at hh
  simp only [smul_eq_mul]
  linarith

def interaction (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) := phi (multi W u)

theorem interaction_ct (W : (Fin k → Q) → ℝ) : Continuous (interaction W) :=
  phi_ct.comp (multi_u W)

theorem slot_test (W : (Fin k → Q) → ℝ) (μ : Trial Q) (i : Fin k) (u : Fin k → Dist Q) :
    av μ (fun x => interaction W (Function.update u i x)) = probe μ (slice W u i) := by
  simp only [interaction,multi_update,probe]
  rfl

theorem slot_diff (W : (Fin k → Q) → ℝ) (μ ν : Trial Q) (i : Fin k) (u : Fin k → Dist Q) :
    diffAt (av μ) (av ν) (interaction W) i u = probe ν (slice W u i) - probe μ (slice W u i) := by
  simp only [diffAt,slot_test]

theorem c_slot_diff (h : ∀ z, W z ∈ Set.Icc 0 b) (hm : Below μ ν)
    (i j : Fin k) (u : Fin k → Dist Q) :
    CTest (fun p => diffAt (av μ) (av ν) (interaction W) i (Function.update u j p)) := by
  simp only [slot_diff]
  exact c_slice h u j i hm.probe_convex

theorem mixed_nonneg (h : ∀ z, W z ∈ Set.Icc 0 b) (hm : Below μ ν ∨ Below ν μ)
    (i j : Fin k) (u : Fin k → Dist Q) :
    0 ≤ diffAt (av μ) (av ν) (diffAt (av μ) (av ν) (interaction W) i) j u := by
  rcases hm with hm|hm
  · exact sub_nonneg.mpr (hm _ (c_slot_diff h hm i j u))
  have hh := hm _ (c_slot_diff h hm i j u)
  have he (v : Fin k → Dist Q) :
      diffAt (av μ) (av ν) (interaction W) i v =
        (-1) * diffAt (av ν) (av μ) (interaction W) i v := by
    rw [slot_diff,slot_diff]
    ring
  change 0 ≤ av ν _ - av μ _
  simp only [he,av_left]
  linarith

def cross (W : (Fin k → Q) → ℝ) (μ ν : Trial Q) :=
  ∑ j, batch (av μ) k fun u => probe ν (slice W u j)

theorem cross_self (W : (Fin k → Q) → ℝ) (μ : Trial Q) :
    cross W μ μ = (k : ℝ) * energy W μ := by
  have he (j : Fin k) : batch (av μ) k (fun u => probe μ (slice W u j)) = energy W μ := by
    have hh := (av_mean μ).resample (interaction_ct W) j
    simp only [slot_test] at hh
    exact hh
  simp only [cross,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem cross_tangent (h : ∀ z, W z ∈ Set.Icc 0 b) (hm : Below μ ν ∨ Below ν μ) :
    cross W μ ν - (k : ℝ)*energy W μ ≤ energy W ν - energy W μ := by
  have hh := batch_tangent (av_mean μ) (av_mean ν) (interaction_ct W) (mixed_nonneg h hm)
  rw [← cross_self, cross,cross,← sum_sub_distrib]
  refine le_trans (sum_le_sum fun i _ => le_of_eq ?_) hh
  have hc (ρ : Trial Q) : Continuous (fun u => probe ρ (slice W u i)) :=
    (probe_ct ρ).comp (slice_u W i)
  rw [← ((av_mean μ).iid k).sub (hc ν) (hc μ)]
  exact congrArg (batch (av μ) k) (funext fun u => (slot_diff W μ ν i u).symm)

theorem energy_bound (W : (Fin k → Q) → ℝ) (μ ν : Trial Q) {c : ℝ}
    (h : ∀ i u, probe μ (slice W u i) ≤ probe ν (slice W u i) + c) :
    energy W μ ≤ energy W ν + (k : ℝ) * c := by
  refine batch_change_bound (av_mean μ) (av_mean ν) (interaction_ct W) ?_
  intro i u
  rw [slot_test,slot_test]
  exact h i u

theorem av_messages_gain (W : (Fin k → Q) → ℝ) (t : ℝ) (μ ν : Trial Q) :
    av ν (gain (messages t W μ)) = t * cross W μ ν :=
  (messages_reg t W μ).gain_av ν

theorem av_self_gain (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Trial Q) :
    av μ (gain (messages t W μ)) = t * ((k:ℝ) * energy W μ) := by
  rw [av_messages_gain,cross_self]

end
end Selection

