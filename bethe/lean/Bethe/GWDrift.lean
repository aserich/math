module
public import Bethe.GWGate

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

theorem expectation {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
    {ν : Measure B} {f : A → B} (h : MeasurePreserving f μ ν) {g : B → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν :=
  (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans (by rw [h.map_eq])

theorem clock_mass {p q : ℝ} (h : 0 ≤ p) (h' : p ≤ q) (h'' : q ≤ 1) :
    Labels.unitLaw.real (Set.Ico p q) = q-p := by
  rw [Measure.real,Labels.unitLaw,Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_self_of_subset_left (show Set.Ico p q ⊆ Set.Icc (0:ℝ) 1 from
      fun _ he => ⟨h.trans he.1,he.2.le.trans h''⟩),
    volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr h')]

namespace Branch
open Bethe.Tree
variable {W c : ℝ} {D : Data W} [D.Positive] (B : Branch D)

variable {p q t s : ℝ} {N i j : ℕ} {u v : B.V}

def small (N : ℕ) (z : B.Bundle) := (B.site z.1).1 ≤ N ∧ (B.site z.2.2).1 ≤ N

def received (c : ℝ) (N : ℕ) (p : ℝ) (z : B.Bundle) :=
  B.observe ((B.cut N p).message c W) (B.mark z 1)

/-- A cut arm with a dummy opposite branch. Once the edge is cut the
choice of that branch and the weight are immaterial. -/
def alone (c : ℝ) (N : ℕ) (q : ℝ) (h : B.H) :=
  B.observe ((B.cut N q).message c W) (h,(⟨0,le_rfl,D.cap⟩,0),h)

def cost (c : ℝ) (N : ℕ) (p q : ℝ) (z : B.Bundle) :=
  if B.small N z then min |B.alone c N q z.1 - B.received c N p z| 1 else 0

theorem cost_unit (c : ℝ) (N : ℕ) (p q : ℝ) (z : B.Bundle) : UnitProb (B.cost c N p q z) := by
  unfold cost; split
  · exact ⟨le_min (abs_nonneg _) zero_le_one,min_le_right _ _⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem mmessage (hc : 0 < c) (N : ℕ) (p : ℝ) :
    Measurable (B.observe ((B.cut N p).message c W)) :=
  B.mobserve ((B.cut N p).out_m hc ((B.cut N p).win_trial hc B.bounded) W)

theorem malone (hc : 0 < c) (N : ℕ) (q : ℝ) : Measurable (B.alone c N q) :=
  (B.mmessage hc N q).comp (measurable_id.prodMk (measurable_const.prodMk measurable_id))

theorem mcost (hc : 0 < c) (N : ℕ) (p q : ℝ) : Measurable (B.cost c N p q) :=
  Measurable.ite ((measurableSet_le (B.msite.comp measurable_fst).fst measurable_const).inter
    (measurableSet_le (B.msite.comp measurable_snd.snd).fst measurable_const))
      ((continuous_abs.measurable.comp (((B.malone hc N q).comp measurable_fst).sub
        ((B.mmessage hc N p).comp (B.marked.measurable.comp
          (measurable_id.prodMk measurable_const))))).min measurable_const)
        measurable_const

theorem gap_at (hp : 0 < p) (hq : q ≤ 1) (c : ℝ) (N : ℕ) (z : B.Bundle) (t : ℝ) :
    B.observe ((B.cut N p).gap (B.cut N q) c W) (B.mark z t) =
      (Set.Ico p q).indicator (fun _ => B.cost c N p q z) t := by
  let v := B.attach z.1 (z.2.1,t) z.2.2
  let i := B.port z.1
  have he : ((B.cut N p).switched (B.cut N q)).use v i ↔ B.small N z ∧ t ∈ Set.Ico p q := by
    change (B.cut N q).drop v i ∧ ¬(B.cut N p).drop v i ↔ _
    rw [show v = _ from rfl,show i = _ from rfl,B.cut_link,B.cut_link]
    exact ⟨fun h => ⟨h.1.1,le_of_not_gt (fun hl => h.2 ⟨h.1.1,hl⟩),h.1.2⟩,
      fun h => ⟨⟨h.1,h.2.2⟩,fun e => h.2.1.not_gt e.2⟩⟩
  change (if ((B.cut N p).switched (B.cut N q)).use v i then
    min |(B.cut N q).message c W v i - (B.cut N p).message c W v i| 1 else 0) = _
  rw [he]
  by_cases ht : t ∈ Set.Ico p q
  · rw [Set.indicator_of_mem ht,cost,and_iff_left ht]
    split
    next hs =>
      have hh : (B.cut N q).message c W v i = B.alone c N q z.1 :=
        B.closed ((B.cut_link ..).mpr ⟨hs,ht.2⟩) ((B.cut_link ..).mpr
          ⟨⟨hs.1,hs.1⟩,hp.trans_le (ht.1.trans ht.2.le)⟩) c
      have hh' : (B.cut N p).message c W v i = B.received c N p z :=
        B.same_message ht.1 (ht.1.trans (ht.2.le.trans hq)) c N z.2.1 z.1 z.2.2
      rw [hh,hh']
    rfl
  rw [Set.indicator_of_notMem ht,ite_eq_right (not_and_of_not_right _ ht)]

theorem drift (hc : 0 < c) (hp : 0 < p) (hpq : p < q) (hq : q ≤ 1) (N : ℕ) :
    (B.cut N p).drift (B.cut N q) c W =
      D.mean * ((q-p) * ∫ z, B.cost c N p q z ∂B.joint) := by
  let f := (B.cut N p).gap (B.cut N q) c W
  have hm := Omit.gap_m (B.clock.ordered N hpq.le) hc B.bounded B.finite
  have hu (v : B.V) (i : ℕ) : UnitProb (f v i) := Omit.gap_unit ..
  have ho : Measurable (B.observe f) := B.mobserve hm
  have hi : Integrable (fun a : B.Bundle × ℝ => B.observe f (B.mark a.1 a.2))
      (B.joint.prod Labels.unitLaw) := int_bound (ho.comp B.marked.measurable) (L:=1)
    (fun a => (abs_of_nonneg (hu _ _).1).trans_le (hu _ _).2)
  change (∫ v, B.tree.star f v ∂B.vertices) = _
  rw [B.average f hm (fun v i _ => (hu v i).1),← expectation B.marked ho,integral_prod _ hi,
    ← integral_const_mul (q-p)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [f,B.gap_at hp hq]
  rw [integral_indicator measurableSet_Ico,setIntegral_const,clock_mass hp.le hpq.le hq,smul_eq_mul]

end Branch
end
end Bethe.GW
