module
public import Bethe.OrdinaryRDE
public import Bethe.IndexedPercolation

@[expose] public section
namespace Bethe.Tree.Numbering.Data
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable {T : Tree} {c W : ℝ} (A : Data T c W)

theorem finiteMean : A.law.FiniteMean ↔ T.FiniteMean := by
  let f (r : Net.Root c W) := ((r.1.near r.2).card:ℝ)
  have he : f ∘ A.root = fun v => (T.degree v : ℝ) := by
    funext v
    unfold f
    simp only [Function.comp_apply,root,A.center,card_image_of_injOn idx_inj.injOn,degree]
  have hm : Measurable f := meas_discrete (fun s : Finset ℕ => (s.card:ℝ)) Net.Pair.mrow
  have hh := A.sample.integrable_comp hm.aestronglyMeasurable
  rw [he] at hh
  exact hh.symm

theorem zero : A.law.Zero ↔ ∀ᵐ v ∂T.μ, T.b v = 0 := by
  have hm : Measurable fun r : Net.Root c W => r.1.b r.2 :=
    measurable_from_prod_countable_left Net.mb
  rw [Net.Law.Zero,A.measure,ae_map_iff A.mroot.aemeasurable (measurableSet_eq_fun hm measurable_const)]
  simp only [root,A.b_idx,arrival]

theorem base : Net.Bond.base A.law = T.B₀ c := by
  have hm : Measurable (Net.Bond.charge (W:=W) (c:=c) (baseBond c)) := by
    apply measurable_from_prod_countable_left
    intro i
    exact meas_sum (Net.mnear i) fun j =>
      (show Measurable (baseBond c) from by unfold baseBond;fun_prop).comp (Net.mw i j)
  rw [Net.Bond.base,Net.Bond.edgeAverage,A.measure,B₀,integral_map A.mroot.aemeasurable hm.aestronglyMeasurable]
  refine congrArg (fun y : ℝ => log (1+c)+y/2) (integral_congr_ae (Eventually.of_forall fun v => ?_))
  unfold Net.Bond.charge root
  dsimp only
  rw [A.center,sum_image idx_inj.injOn]
  refine sum_congr rfl fun i _ => congrArg (baseBond c) ?_
  have he : step T v [] i = [i] := by simp [step,itinerary,avoids]
  rw [← he,A.w_idx]
  rfl

end
end Bethe.Tree.Numbering.Data

namespace Bethe.GW.Data
noncomputable section
open Real MeasureTheory
open scoped ENNReal

variable {W c w : ℝ} (D : Data W) [D.Positive] (hc : 0 < c)
    (hz : ∀ᵐ s ∂D.sites, s.2.val = 0)
    (hu : ∀ᵐ e ∂D.weights, e.val = w)

theorem rooted_finite : (D.rooted hc).FiniteMean :=
  (Tree.primary hc D.branches.bounded).finiteMean.mpr D.finite_mean

include hz in
theorem rooted_zero : (D.rooted hc).Zero :=
  (Tree.primary hc D.branches.bounded).zero.mpr
    ((measurePreserving_fst (ν:=D.branches.grove)).quasiMeasurePreserving.ae hz)

theorem rooted_base : Net.Bond.base (D.rooted hc) = D.limitTree.B₀ c :=
  (Tree.primary hc D.branches.bounded).base

include hz hu

theorem ordinary_threshold (h₁ : c < 1) (hw : 0 ≤ w) :
    ((D.rooted hc).bethe = (Net.Bond.base (D.rooted hc):EReal) ↔
      ENNReal.ofReal (w/(1+c+w)) * (D.factorial / ENNReal.ofReal D.mean) ≤ 1) ∧
    (Net.Bond.percolation (D.rooted hc) = 0 ↔
      ENNReal.ofReal (w/(1+c+w)) * (D.factorial / ENNReal.ofReal D.mean) ≤ 1) := by
  rw [← Net.Bond.iff_zero _ hc (D.rooted_finite hc) (D.rooted_zero hc hz) h₁,
    rooted_base,rooted_value,EReal.coe_eq_coe_iff]
  exact ⟨D.threshold hc hw hz hu h₁,D.threshold hc hw hz hu h₁⟩

theorem ordinary_heavy_tail (hw : 0 < w) (hs : D.second = ∞) :
    (Net.Bond.base (D.rooted hc):EReal) < (D.rooted hc).bethe := by
  rw [rooted_base,rooted_value,EReal.coe_lt_coe_iff]
  exact D.heavy_tail hc hz hu hw hs

end
end Bethe.GW.Data
