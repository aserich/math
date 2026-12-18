module
public import Sockets.CostTable

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [Fintype Q] {hA : (free A).Nonempty} {R : Rate Q} {f : Dist Q → ℝ}
  {μ ν : Fin k → Trial Q}
variable {W : Rate (Config Q k)} {V : Fin d → Rate (Config Q k)} {h : ℝ}

/- Simultaneous one-site tests dominate the change in the full interaction. -/
omit [DecidableEq Y] in
theorem test_witness (l : Block W b) (μ ν : Fin k → Trial Q) (p : Dist Q) :
    ∃ D : Fin k → Rate Q, (∀ i, Block (D i) b) ∧
      H W μ - H W ν ≤ price μ D - price ν D := by
  let G (i : Fin k) (u : Fin k → Dist Q) :=
    av (μ i) (gain (testAt W u i)) - av (ν i) (gain (testAt W u i))
  have hc (i) (ρ : Trial Q) : Continuous fun u => av ρ (gain (testAt W u i)) := by
    have hh := (av_rules ρ).refresh_ct (edge_ct l.toRegular) i
    simp only [testAt_gain] at hh
    exact hh
  have ha (i) : ∃ v, ∀ u, G i u ≤ G i v := by
    obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn
      ⟨fun _ => p, Set.mem_univ _⟩
      (((hc i (μ i)).sub (hc i (ν i))).continuousOn)
    exact ⟨v,fun _ => hv (Set.mem_univ _)⟩
  choose v hv using ha
  refine ⟨fun i => testAt W (v i) i,fun _ => l.slice _ _,?_⟩
  rw [price,price,← sum_sub_distrib,sub_le_iff_le_add']
  exact H_change l.toChan μ ν _ fun i u => sub_le_iff_le_add'.mp (hv i u)

variable [Nonempty S] [NeZero n] [NeZero N]

theorem quote_mean (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty)
    (p : Dist Q) (i : Fin k) (hf : Continuous f) :
    rowBenchmark M tag hA N (fun μ => av (μ i) f) =
      av (gridVec p N (meanLaw M tag hA) i) f := by
  have he (e : Design n tag) :
      av (netLaw M A e N) (fun q => av (population M hA e q i) f) =
      grid N (fun j => av (lawAt M A e j) (fun q => av (population M hA e q i) f)) :=
    av_gridLaw _ _ _ ((av_ct hf).comp (population_coord _ _ _ _))
  simp only [gridVec,av_gridLaw _ _ _ hf,meanLaw_av _ _ _ _ _ hf,rowBenchmark,he]
  exact uni_grid (wireLaw n tag) N fun e j =>
    av (lawAt M A e j) (fun q => av (population M hA e q i) f)

theorem quote_tests (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty)
    (p : Dist Q) (hb : 1 ≤ b) (l : ∀ i, Chan (D i) b) :
    rowBenchmark M tag hA N (H (testRow D)) =
      price (gridVec p N (meanLaw M tag hA)) D := by
  rw [funext (test_fee hb l)]
  simp only [price,← quote_mean M tag hA p _ (l _).gain_ct]
  unfold rowBenchmark
  rw [← Dist.sum (wireLaw n tag) univ (fun e i => av (netLaw M A e N) fun q =>
    av (population M hA e q i) (gain (D i)))]
  exact (wireLaw n tag).eq fun e => av_sum univ (f := fun q i =>
    av (population M hA e q i) (gain (D i))) fun i _ =>
      (av_ct (l i).gain_ct).comp (population_coord M hA e i)

end
end Sockets

