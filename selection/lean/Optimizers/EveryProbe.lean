module
public import Optimizers.Parameters

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

/-- The selected optimizer is independent of the positive box used for the proof. -/
theorem extend_box (H : Window W a b) (ha : a < 1) (hk : 1 ≤ k)
    (ht : 0 ≤ t) (hm : Chosen p W t a b (profile p W t) μ)
    (hn : Attains p W t ν) (hv : ∀ i, 0 < v i) : probe ν v ≤ probe μ v := by
  classical
  by_cases h : Nonempty Q
  · obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ v univ_nonempty
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ v univ_nonempty
    have H' : Window W (min a (v i)) (max b (v j)) := by
      exact ⟨lt_min H.pos (hv i),(min_le_left _ _).trans H.low,H.high.trans (le_max_left _ _),
        fun z => ⟨(min_le_left _ _).trans (H.mem z).1,(H.mem z).2.trans (le_max_left _ _)⟩⟩
    have ho := (optimum H ht p).1
    obtain ⟨ρ,hr,_⟩ := distinguished H' ((min_le_left _ _).trans_lt ha) hk ht ho
    have hc : Chosen p W t a b (profile p W t) ρ := by
      refine ⟨hr.1,fun τ hτ z hz => hr.2 τ hτ z (fun l =>
        ⟨(min_le_left _ _).trans (hz l).1,(hz l).2.trans (le_max_left _ _)⟩)⟩
    have he := (distinguished H ha hk ht ho).unique hc hm
    rw [← he]
    exact hr.2 _ hn v (fun l => ⟨(min_le_right _ _).trans (hi l (mem_univ _)),
      (hj l (mem_univ _)).trans (le_max_right _ _)⟩)
  · exact hm.2 ν hn _ (fun i => (h ⟨i⟩).elim)

theorem everywhere (H : Window W a b) (ha : a < 1) (hk : 1 ≤ k)
    (ht : 0 ≤ t) (hm : Chosen p W t a b (profile p W t) μ)
    (hn : Attains p W t ν) (hv : 0 ≤ v) : probe ν v ≤ probe μ v := by
  let f (n : ℕ) := fun i => v i + 1 / ((n:ℝ)+1)
  have he : Tendsto f atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [f] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add (v i)
  apply le_of_tendsto_of_tendsto ((probe_ct ν).continuousAt.tendsto.comp he)
    ((probe_ct μ).continuousAt.tendsto.comp he)
  exact Eventually.of_forall fun n => extend_box H ha hk ht hm hn (v:=f n)
    (fun i => add_pos_of_nonneg_of_pos (hv i) (by positivity))

end
end Selection.Optimizers
