module
public import Optimizers.Support

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

/-- Replace all the coordinates except one. Equality of energies forces
the last intervention to have zero mean under the dominating law. -/
theorem last_intervention (H : Window W a b) (h : Dominates a b μ ν)
    (he : energy W μ = energy W ν) (i : Fin k) :
    0 ≤ batch (av ν) k (diffAt (av ν) (av μ) (interaction W) i) := by
  let s := univ.erase i
  have hn (j u) : 0 ≤ diffAt (av μ) (av ν) (interaction W) j u := by
    rw [slot_diff]
    exact sub_nonneg.mpr (h _ (slice_mem H.mem u j))
  have hl := partials_mono (av_mean μ) (av_mean ν) (interaction_ct W) hn s
  have hb : partials (av μ) (av ν) s = partials (av ν) (av μ) (insert i ∅) := by
    funext j
    by_cases hj : j = i <;> simp [partials,s,hj]
  have hd := partials_diff (av_mean ν) (av_mean μ) (interaction_ct W) (notMem_empty i)
  rw [← hb,partials_empty,tensor_same] at hd
  rw [← hd,sub_nonneg]
  change energy W ν ≤ _
  rw [← he]
  exact hl

theorem equal_on_support (H : Window W a b) (h : Dominates a b μ ν)
    (he : energy W μ = energy W ν) (i : Fin k)
    {u : Fin k → Dist Q} (hu : ∀ j, Reached (av ν) (u j)) :
    probe μ (slice W u i) = probe ν (slice W u i) := by
  refine le_antisymm (h _ (slice_mem H.mem u i)) (le_of_not_gt fun hp => ?_)
  let f := diffAt (av ν) (av μ) (interaction W) i
  have hf : Continuous f :=
    diffAt_ct (av_mean ν).toRules (av_mean μ).toRules (interaction_ct _) i
  have hn (x) : 0 ≤ (-f) x := by
    rw [Pi.neg_apply,show f x = _ from slot_diff W ν μ i x,neg_sub]
    exact sub_nonneg.mpr (h _ (slice_mem H.mem x i))
  have hh : 0 < (-f) u := by
    rw [Pi.neg_apply,show f u = _ from slot_diff W ν μ i u,neg_sub]
    exact sub_pos.mpr hp
  have hl := reached_list (av_mean ν).toRegular (av_support ν) hu _ hf.neg hn hh
  have hi := ((av_mean ν).iid k).toRules.sub (continuous_const (y:=(0:ℝ))) hf
  simp only [((av_mean ν).iid k).const,zero_sub] at hi
  change batch (av ν) k (-f) = _ at hi
  rw [hi] at hl
  exact not_lt.mpr (last_intervention H h he i) (neg_pos.mp hl)

end
end Selection.Optimizers
