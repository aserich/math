module
public import Bethe.PaletteFinite
public import Bethe.PaintTags
public import Bethe.ExtendedVariational

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
open Bethe.Tree MeasureTheory
variable {X : Type} [Fintype X] [DecidableEq X] {w W ε : ℝ}
structure Law (p : X → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  tot : ∑ i, p i = 1

omit [DecidableEq X] in
theorem Law.mem {p : X → ℝ} (h : Law p) (i : X) : p i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨h.nn i,(single_le_sum (f:=p) (fun j _ => h.nn j) (mem_univ i)).trans_eq h.tot⟩

omit [DecidableEq X] in
theorem Law.row {p : X × X → ℝ} (h : Law p) : Law (rows p) :=
  ⟨fun _ => sum_nonneg fun _ _ => h.nn _,by rw [← h.tot,Fintype.sum_prod_type];rfl⟩

omit [DecidableEq X] in
theorem Law.col {p : X × X → ℝ} (h : Law p) : Law (cols p) :=
  ⟨fun _ => sum_nonneg fun _ _ => h.nn _,by rw [← h.tot,Fintype.sum_prod_type,sum_comm];rfl⟩

omit [DecidableEq X] in
theorem control {f : ℝ → (X → ℝ) → ℝ}
    (hf : Continuous (fun z : ℝ × (X → ℝ) => f (max 0 z.1) z.2))
    (W : ℝ) (he : 0 < ε) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ w ∈ Set.Icc (0:ℝ) W, ∀ p, Law p →
      |f w p| ≤ C ∧ ∀ u, Law u → (∀ i, |p i - u i| ≤ δ) → |f w p - f w u| < ε := by
  have h := isCompact_Icc (a:=((0,0):ℝ × (X → ℝ))) (b:=(W,1))
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (h.uniformContinuousOn_of_continuous hf.continuousOn) ε he
  refine ⟨|C|,δ/2,abs_nonneg _,half_pos hδ,?_⟩
  intro w hw p hp
  have h1 (p : X → ℝ) (hp : Law p) : (w,p) ∈ Set.Icc ((0,0):ℝ × (X → ℝ)) (W,1) :=
    ⟨⟨hw.1,fun i => (hp.mem i).1⟩,hw.2,fun i => (hp.mem i).2⟩
  constructor
  · simpa [max_eq_right hw.1] using (hC _ (h1 p hp)).trans (le_abs_self C)
  intro u hu ha
  have hh : dist (w,p) (w,u) < δ := by
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨hδ,lt_of_le_of_lt ((dist_pi_le_iff (half_pos hδ).le).mpr (by simpa [Real.dist_eq] using ha))
      (half_lt_self hδ)⟩
  simpa [max_eq_right hw.1,Real.dist_eq] using hd _ (h1 p hp) _ (h1 u hu) hh

theorem cont_site (a : X) :
    Continuous (fun z : ℝ × (X → ℝ) => site a (max 0 z.1) z.2) := by
  unfold site ent gain pin
  apply Continuous.add
  · exact continuous_finsetSum _ fun i _ => continuous_negMulLog.comp (by fun_prop)
  · apply continuous_finsetSum;intro i _; split_ifs <;> fun_prop

theorem cont_edge :
    Continuous (fun z : ℝ × (X × X → ℝ) => edge (max 0 z.1) z.2) := by
  have hl : Continuous (fun z : ℝ × (X × X → ℝ) => log (1+max 0 z.1)) :=
    Continuous.log (by fun_prop) (fun z => by positivity)
  have hg : Continuous (fun z : ℝ × (X × X → ℝ) => gain z.2 (equal (max 0 z.1))) := by
    apply continuous_finsetSum;intro i _
    apply Continuous.mul (by fun_prop)
    unfold equal; split_ifs
    · exact hl
    · exact continuous_const
  unfold edge
  exact Continuous.sub (Continuous.sub (Continuous.add
    (continuous_finsetSum _ fun i _ => continuous_negMulLog.comp (by fun_prop)) hg)
    (Continuous.add (continuous_finsetSum _ fun i _ => continuous_negMulLog.comp (by unfold rows; fun_prop))
      (continuous_finsetSum _ fun i _ => continuous_negMulLog.comp (by unfold cols; fun_prop)))) hl
end
end Bethe.PaletteCount
