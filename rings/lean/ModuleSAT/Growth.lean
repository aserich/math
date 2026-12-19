module
public import ModuleSAT.MarginGrid

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}

/-- A lower bound on positive fixed-law failure transfers to random
    projections everywhere the pressure has become positive. -/
theorem below_margin (h : Density M t) (hd : Thin D)
    (hp : 0 < pressure w H t)
    (hm : ∀ μ, update w t 0 μ = μ → 0 < miss w H μ → c ≤ miss w H μ) (ha : a < c) :
    Vanishes (fun n => chance (paired w (n+1) (M n) (D n))
      (fun z => predicted w H z ≤ a)) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    lt_of_lt_of_le h (chance_nn _ _),fun b hb => ?_⟩
  obtain ⟨δ,hu,hδ⟩ := ((positive_test w H h hd hp _ (half_pos hb)).and small_pos).exists
  let A := {μ | δ ≤ miss w H μ ∧ miss w H μ ≤ a}
  have hc : IsClosed A := isClosed_Icc.preimage (miss_ct w H)
  have he := survey_gap (A := A) w hc (residual_ct w t) (residual_nn w t)
    (fun μ hμ hz => ha.not_ge ((hm μ (residual_fixed h.nonneg hz)
      (hδ.trans_le hμ.1)).trans hμ.2)) (residual_next w h hd)
  filter_upwards [hu,(show Tendsto _ _ _ from he).eventually_lt_const (half_pos hb)] with n hn hn'
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_eq (add_lt_add hn hn') (add_halves _))
  refine le_trans (chance_mono _ ?_) (chance_pair _ _ _)
  intro z hz
  rcases le_total (predicted w H z) δ with hh | hh
  · exact Or.inl hh
  exact Or.inr ⟨hh,hz⟩

theorem positive_growth (ht : 0 ≤ t) (hs : t < s) (hp : 0 < pressure w H t)
    (hm : ∀ μ, update w t 0 μ = μ → 0 < miss w H μ → c ≤ miss w H μ) :
    (s-t)*log 2*c ≤ pressure w H s - pressure w H t := by
  let h := count_density ht
  obtain ⟨B,hB,hu⟩ := pressure_slope w H h (count_density (ht.trans hs.le)) hs span_thin.sparse
  rw [mul_comm _ c,← le_div_iff₀ (mul_pos (sub_pos.mpr hs) log2_pos)]
  by_contra! hh
  obtain ⟨a,ha,ha'⟩ := exists_between hh
  have he := below_margin h span_thin hp hm ha'
  have hl := ((show Tendsto _ _ _ from he).const_sub 1).mul_const a
  rw [sub_zero,one_mul] at hl
  apply ha.not_ge
  apply le_of_tendsto_of_tendsto hl hB
  filter_upwards [hu] with n hn
  rw [← paired_view] at hn
  rw [← chance_not]
  exact (chance_below _ (fun z => miss_nn w H (survey z)) (fun _ _ h =>
    (not_le.mp h).le)).trans hn

theorem growth_grid (hk : 3 ≤ k) (ht : 0 < t) (hs : t < s)
    (hp : 0 < pressure (iid p k) H t) (n : ℕ) [NeZero n] :
    (s-t)*log 2*safety p k H t n ≤
      pressure (iid p k) H s - pressure (iid p k) H t :=
  positive_growth ht.le hs hp (fun _ he hh =>
    (safety_le _ _ _ ht.le _ _).trans_eq (separation_exact hk ht.le he hh))

theorem failure_fixed (ht : 0 ≤ t) (hp : 0 < pressure w H t) :
    ∃ μ, update w t 0 μ = μ ∧ 0 < miss w H μ := by
  by_contra hh
  let a := pressure w H (t+1) - pressure w H t
  have he := positive_growth ht (show t < t+1 by linarith) hp
    (c := (a+1) / log 2) (fun μ hf he => (hh ⟨μ,hf,he⟩).elim)
  rw [add_sub_cancel_left,one_mul,mul_div_cancel₀ _ log2_pos.ne'] at he
  exact (lt_add_one a).not_ge he

end
end ModuleSAT

