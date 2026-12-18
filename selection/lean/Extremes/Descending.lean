module
public import Extremes.Reward

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


/-- A descending chain of experiments has a unique weak limit. -/
theorem descending {x : ℕ → Trial Bool} (hd : ∀ i j, i ≤ j → Below (x j) (x i)) :
    ∃ μ, Tendsto x atTop (𝓝 μ) := by
  have hc : ∀ u v, MapClusterPt u atTop x → MapClusterPt v atTop x → Below u v := by
    intro u v hu hv
    have hu' (i : ℕ) : Below u (x i) := by
      apply (below_closed continuous_id (continuous_const (y := x i))).mem_of_mapClusterPt hu
      exact (eventually_ge_atTop i).mono fun j hj => hd i j hj
    apply (below_closed (continuous_const (y := u)) continuous_id).mem_of_mapClusterPt hv
    exact Eventually.of_forall hu'
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_mapClusterPt (u:=x) (f:=atTop) (by simp)
  refine ⟨u,isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (by simp) ?_⟩
  exact fun v _ hv => (hc v u hv hu).antisymm (hc u v hu hv)


variable {W : (Fin k → Bool) → ℝ}

theorem update_fair (hw : 0 ≤ W) (ht : 0 ≤ t) (μ : Trial Bool) :
    Bary prior (response prior W t 0 μ) := by
  obtain ⟨_,hb,h⟩ := finite_cap W hw
  exact response_bary (Valid.zero hb) h ht prior μ

theorem upper_limit (hw : 0 ≤ W) (ht : 0 ≤ t) :
    ∃ ν, Tendsto (fun n : ℕ => (response prior W t 0)^[n] reveal) atTop (𝓝 ν) ∧
        response prior W t 0 ν = ν ∧
        ∀ μ, response prior W t 0 μ = μ → Below μ ν := by
  obtain ⟨b,hb,h⟩ := finite_cap W hw
  let l : Valid (0:Rate Bool) b := Valid.zero hb
  let R := response prior W t 0
  let x := fun n : ℕ => R^[n] reveal
  have step (i : ℕ) : x (i+1) = R (x i) := Function.iterate_succ_apply' _ _ _
  have one (i : ℕ) : Below (x (i+1)) (x i) := by
    induction i with
    | zero => exact top (update_fair hw ht reveal)
    | succ i ih =>
      rw [step (i+1),step i]
      rw [step i] at ih
      exact Below.response_le l h ht prior ih
  have desc : ∀ i j, i ≤ j → Below (x j) (x i) := by
    intro i j ij
    induction ij with
    | refl => exact Below.refl _
    | step _ ih => exact (one _).trans ih
  obtain ⟨ν,hν⟩ := descending desc
  refine ⟨ν,hν,?_,?_⟩
  · have v : Varies fun _ : Trial Bool => (0:Rate Bool) := l.fixed
    have hc : Continuous R := response_ct prior continuous_const continuous_const continuous_id
      @v (fun _ => l) (fun _ => h) (fun _ => ht)
    have hs := (tendsto_add_atTop_iff_nat 1).2 hν
    simp only [step] at hs
    exact tendsto_nhds_unique ((hc.tendsto _).comp hν) hs
  · intro μ hm
    have e (i : ℕ) : Below μ (x i) := by
      induction i with
      | zero => exact top (((fixed_iff h hb ht).2 hm).1)
      | succ i ih =>
        rw [step]
        exact hm ▸ (show Below (response prior W t 0 μ) (R (x i)) from Below.response_le l h ht prior ih)
    apply (below_closed (continuous_const (y := μ)) continuous_id).mem_of_tendsto hν
    exact Eventually.of_forall e
end
end Selection.Extremes
