module
public import OddSpin.OldPair

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The two-, three-, and four-leaf contributions -/

open Moment OneStep Set
variable {ms : List ℝ} {F : Observable} {v : ℝ → ℝ} {n : ℕ}

def read01 (v : ℝ → ℝ) (T : Shape) := v (T 0 1)

lemma front_test (hv : Test v) : Test (read01 v) :=
  hv.comp (u:=fun T : Shape => T 0 1) (by fun_prop)

lemma front_step (hf : Known ms F) (hv : Test v) (hn : 2≤n)
    {A : Team} (hs : smallSet n A) :
    pairU n (read01 v) (step F n A) =
      (∑ i ∈ Finset.range n \ A, pairU n (read01 v) (F n (insert i A))) -
        n * pairU (n+1) (read01 v) (F (n+1) (insert n A)) := by
  rw [pair_step (by omega) (front_test hv) hf hs]
  simp only [read01,pick_at (show 0 < n by omega) (show 1 < n by omega),id_eq]; rfl

lemma pair_two (hf : Known ms F) (hv : Test v) :
    pairU 2 (read01 v) (coef F 2 2 ∅) =
      pairU 2 (read01 v) (F 2 {0,1}) -
      2 * (pairU 3 (read01 v) (F 3 {0,2}) + pairU 3 (read01 v) (F 3 {1,2})) +
      3 * pairU 4 (read01 v) (F 4 {2,3}) := by
  rw [pair_coef,front_step (hf.coef _) hv le_rfl (by simp [smallSet]),
    show (Finset.range 2 \ ∅) = ({0,1} : Team) by decide,Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have he : coef F 1 = step F := by funext n A T; simp [coef]
  rw [he,front_step hf hv le_rfl (by simp [smallSet]),front_step hf hv le_rfl
    (n:=2) (by simp [smallSet]),front_step hf hv (n:=3) (by decide) (by simp [smallSet])]
  have hi (i : ℕ) : insert i (∅:Team) = {i} := rfl
  simp only [hi]
  rw [show (Finset.range 2 \ {0}) = ({1}:Team) by decide,
    show (Finset.range 2 \ {1}) = ({0}:Team) by decide,
    show (Finset.range 3 \ {2}) = ({0,1}:Team) by decide,
    Finset.sum_insert (by decide)]
  simp only [Finset.sum_singleton,show ({1,0}:Team) = {0,1} by decide,
    show ({2,0}:Team) = {0,2} by decide,show ({2,1}:Team) = {1,2} by decide,
    show ({3,2}:Team) = {2,3} by decide]
  norm_num; ring

def three (r u v : ℝ → ℝ) :=
  ∫ T, r (T 0 2) * u (T 1 2) * v (T 0 1) ∂law 3
def four (r : Shape → ℝ) (u v : ℝ → ℝ) :=
  ∫ T, r T * u (T 2 3) * v (T 0 1) ∂law 4

def leadingTerm (r u v : Box forest) :=
  slotProd u v 0 - 4*three (Moment.pair r) (Moment.pair u) (Moment.pair v) +
    3*four (Tree.raw r 4) (Moment.pair u) (Moment.pair v)

lemma flip_three {r u : ℝ → ℝ} (hr : Measurable r) (hu : Measurable u)
    (hv : Measurable v) :
    (∫ T, r (T 1 2) * u (T 0 2) * v (T 0 1) ∂law 3) = three r u v := by
  have hp := swap_correct (n:=3) (i:=0) (j:=1) (by decide) (by decide)
  let g := fun T : Shape => r (T 0 2) * u (T 1 2) * v (T 0 1)
  have hg : Measurable g := by unfold g; fun_prop
  have he := integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable
    (μ:=law 3)
  rw [hp.map_eq] at he
  refine Eq.trans ?_ he.symm
  refine integral_congr_ae ?_
  filter_upwards [valid_ae 3] with T h
  simp [g,pick,Equiv.swap_apply_def,h.comm 1 0]


end
end OddSpin.Layer
