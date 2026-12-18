module
public import Bethe.SheetLaw

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Graph Bethe.Tree Sampled
open scoped Graph.SheetMeasure
variable {G : Graph} (M : Model G) {r : ℕ} {C : ℝ} {F : ∀ T : Bethe.Tree, T.V → ℝ}

theorem lift_marks {W : ℝ} (h : M.Marks W) {m : ℕ} [NeZero m] (σ : G.Sheets m) :
    (M.lifted σ).Marks W :=
  ⟨h.1,fun v => h.2.1 v.1,fun e => h.2.2 e.1⟩

theorem lifted_ball_error (hF : BallTest r C F) (n : ℕ) (σ : G.Sheets (n+1)) :
    |(M.lifted σ).ballTest r F - (∫ v, F M.unroll v ∂M.unroll.μ)| ≤
      (G.lift σ).badN r / (G.n*(n+1:ℕ)) * C := by
  obtain ⟨W,hW⟩ := M.marks
  have he := (same_iff_weak ((M.lifted σ).unroll_bounded (M.lift_marks hW σ))
    (M.unroll_bounded hW)).mp (M.lift_same σ)
  have he' := tendsto_nhds_unique (he r C F hF) tendsto_const_nhds
  rw [← he',abs_sub_comm,← lift_n σ]
  exact (M.lifted σ).ball_error hF

theorem cover_ball_mean (hF : BallTest r C F) :
    Tendsto (fun n => (Dist.uniform (G.Sheets (n+1))).E fun σ =>
      |(M.lifted σ).ballTest r F - (∫ v, F M.unroll v ∂M.unroll.μ)|) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := G.degree_cap
  have hC : 0 ≤ C := (abs_nonneg _).trans (hF.bound M.unroll (Classical.arbitrary G.V))
  have hn : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n => G.bad_bound d r / (G.n*(n+1:ℕ)) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_const_nhds (x:=G.bad_bound d r) |>.div_atTop (hn.const_mul_atTop G.n_pos)).mul_const C
  apply squeeze_zero' (Eventually.of_forall fun _ => Dist.nonneg _ fun _ => abs_nonneg _) _ ht
  filter_upwards [eventually_ge_atTop (2*(d+1)^r)] with n hn
  refine ((Dist.uniform _).mono (M.lifted_ball_error hF n)).trans ?_
  rw [Dist.right,Dist.div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mean_bad hd (hn.trans (Nat.le_succ _)))
    (mul_nonneg G.n_pos.le (Nat.cast_nonneg _))) hC

/-- Weak convergence of the actual induced balls of uniform lifts to
the unrolled tree with a uniform base vertex, in probability. -/
theorem random_cover_local :
    WeakInProb G.draws (G:=fun _ σ => G.lift σ) (fun _ σ => M.lifted σ) M.unroll := by
  intro r C F hF
  exact G.draws_inProb _ _ (M.cover_ball_mean hF)

/-- Corollary 1a with a product of uniform permutation measures and
both modes of convergence expressed using that measure. -/
theorem random_covers :
    M.bethe ≤ M.pressure ∧ M.bethe = sInf M.allCovers ∧
    InProb G.draws (fun _ σ => (M.lifted σ).pressure) M.bethe ∧
    InL1 G.draws (fun _ σ => (M.lifted σ).pressure) M.bethe := by
  refine ⟨M.lower_bound,M.all_covers.2.1,G.draws_inProb _ _ M.cover_L1,
    fun _ => Integrable.of_finite,?_⟩
  refine M.cover_L1.congr' (Eventually.of_forall fun n => ?_)
  exact (G.draw_mean n (fun σ => |(M.lifted σ).pressure - M.bethe|)).symm

end
end Bethe.Model
