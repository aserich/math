module
public import Optimizers.Interior

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

theorem dense_reached (ha : ∀ q : Dist Q, (∀ i, 0 < q i) → Reached (av μ) q) (p : Dist Q) :
    Reached (av μ) p := by
  let δ : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  let c (n : ℕ) := 1 + (Fintype.card Q:ℝ)*δ n
  have hc (n : ℕ) : 0 < c n := by unfold c δ; positivity
  have hp (n : ℕ) (i : Q) : 0 < (p i + δ n)/c n :=
    div_pos (add_pos_of_nonneg_of_pos (p.2.1 i) (by unfold δ; positivity)) (hc n)
  let q (n : ℕ) : Dist Q :=
    ⟨fun i => (p i + δ n)/c n,fun i => (hp n i).le,by
     rw [← Finset.sum_div,sum_add_distrib,show ∑ i, p i = 1 from p.2.2,sum_const,card_univ,nsmul_eq_mul]
     exact div_self (hc n).ne'⟩
  suffices hh : Tendsto q atTop (𝓝 p) from
    (reached_closed _).mem_of_tendsto hh (Eventually.of_forall fun n => ha _ (hp n))
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto c atTop (𝓝 1) := by
    simpa [c] using (ht.const_mul (Fintype.card Q:ℝ)).const_add 1
  simpa [q,Pi.div_def] using! ((ht.const_add (p i)).div hv (by simp))

variable [Nonempty Q] {θ : ℝ}

theorem full_support (g : Stable μ L θ b) (hta : 0 < θ^2) (htb : θ^2 < 1)
    (hn : μ ≠ pureLaw (Dist.uniform Q)) (p : Dist Q) : Reached (av μ) p := by
  obtain ⟨x,hx,he⟩ := (alternative μ (Dist.uniform Q)).resolve_left hn
  exact dense_reached (g.interior hx he hta htb) p

end
end Selection.Optimizers
