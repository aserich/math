import GeneralBMS
open Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel
noncomputable section
namespace Codes.Coding

theorem ent_order {X : Type} [Fintype X] {μ ν : Trial X} (h : Below μ ν) :
    av ν entropy ≤ av μ entropy := by
  have hc : CTest (fun p : Selection.Dist X => -entropy p) := by
    refine ⟨entropy_ct.neg,?_⟩
    intro p q r a b ha hb he hr
    simp only [entropy,neg_neg,Selection.Dist.E,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [hr i]
    exact Real.convexOn_mul_log.2 (p.nn i) (q.nn i) ha hb he
  simpa only [av,integral_neg,neg_le_neg_iff] using h _ hc

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
variable {d m k : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
    (W : Fin d → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (W i x)]
    (V : Fin d → Bool → Measure Z) [∀ i x, IsProbabilityMeasure (V i x)]

theorem graph_order (h : ∀ i, Finer (exactChannel V i) (exactChannel W i)) (n : ℕ) :
    codeEntropy (design v w (exactChannel W)) n ≤ codeEntropy (design v w (exactChannel V)) n := by
  let P := design v w (exactChannel W)
  let R := design v w (exactChannel V)
  have hb : (1:ℝ) ≤ 2 := by norm_num
  have hl : Finer R.model.localObs P.model.localObs :=
    stack_order hb hb (fun i => (exact_chan V i).lift_map (fun z : Config Bool d => z i))
      (fun i => (exact_chan W i).lift_map (fun z : Config Bool d => z i))
      (fun i => pull_order _ (h i))
  have hp (i : Fin n) : Chan (observed P.model i) (2^d) :=
    (testRow_chan hb (exact_chan W)).lift_map (fun z : Words n d => z i)
  have hq (i : Fin n) : Chan (observed R.model i) (2^d) :=
    (testRow_chan hb (exact_chan V)).lift_map (fun z : Words n d => z i)
  have hc := one_le_pow₀ (n:=d) hb
  have ho := stack_order hc hc hq hp (fun i => pull_order (fun z : Words n d => z i) hl)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Selection.Dist.mono (wireLaw n P.tag) (fun e => ent_order
    (compare_out (stack_chan hc hq) (stack_chan hc hp) ho (lottery (code_nonempty P e))))

def optimum := sSup (Set.range (fun x => functional (design v w (exactChannel W)) x / Real.log 2))

variable [NeZero k] [NeZero d]
theorem optimum_limit (hs : ∀ i, Sym (W i)) :
    Tendsto (fun n => codeEntropy (design v w (exactChannel W)) n / Real.log 2)
      atTop (𝓝 (optimum v w W)) := by
  obtain ⟨x,_,_,hm,ht⟩ := bms v w W hs
  let f := fun y => functional (design v w (exactChannel W)) y / Real.log 2
  have hx : IsGreatest (Set.range f) (f x) := ⟨⟨x,rfl⟩,by rintro _ ⟨y,rfl⟩;exact hm y⟩
  unfold optimum
  rw [hx.csSup_eq]
  exact ht

theorem ordered_noise {I : Type} [Preorder I] {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    (L : ∀ i, Fin d → Bool → Measure (Ω i)) [∀ i j x, IsProbabilityMeasure (L i j x)]
    (hs : ∀ i j, Sym (L i j))
    (h : ∀ i j, i ≤ j → ∀ u, Finer (exactChannel (L j) u) (exactChannel (L i) u)) :
    Monotone (fun i => optimum v w (L i)) := by
  intro i j hij
  exact le_of_tendsto_of_tendsto' (optimum_limit v w _ (hs i)) (optimum_limit v w _ (hs j))
    (fun n => div_le_div_of_nonneg_right (graph_order v w _ _ (h i j hij) n)
      (Real.log_nonneg (by norm_num)))
end Codes.Coding
