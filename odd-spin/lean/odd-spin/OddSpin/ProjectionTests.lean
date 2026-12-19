module
public import OddSpin.FourthMoment
public import OddSpin.PhaseProjection

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Projected tests in the replicon inequality -/
open Set Moment OneStep Replica
variable {r x u w : Box forest} {m q b d a c δ ρ Q V : ℝ}

def thirdTest (r : Box forest) (t : Tr) := Moment.pair r t.2.1
def switch := pick 4 (fun i => (i+2)%4)
lemma switch_law : MeasurePreserving switch (law 4) (law 4) := by
  apply sample le_rfl (fun _ _ => Nat.mod_lt _ (by decide))
  intro i hi j hj
  change i<4 at hi
  change j<4 at hj
  change (i+2)%4 = (j+2)%4 → _
  omega

lemma switch_product (m : ℝ) (f : ℕ → ℝ) (T : Shape) :
    treeProduct m f 4 (switch T) = treeProduct m f 4 T := by
  let σ := fun i : ℕ => (i+2)%4
  have hi : Set.InjOn σ (Finset.range 4 : Team) := by
    intro i ha j hb
    simp only [Finset.mem_coe,Finset.mem_range] at ha hb
    unfold σ; omega
  have hv : ∀ i ∈ Finset.range 4, ∀ j ∈ Finset.range 4, m ≤ switch T i j ↔ m ≤ T (σ i) (σ j) :=
    fun i hi j hj => by rw [switch,pick_at (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]
  have he := image_parts hv
  rw [show (Finset.range 4).image σ = Finset.range 4 by decide] at he
  rw [treeProduct,treeProduct,← he,Finset.prod_image (inj_parts hi)]
  exact Finset.prod_congr rfl fun A hA => congrArg f
    (Finset.card_image_of_injOn (hi.mono (Finset.coe_subset.mpr (part_sub hA)))).symm

def fourthTest (r : Box forest) : Qu → ℝ :=
  (observe fourthView (law 4) (fun T => Tree.raw r 4 (switch T))).choose

lemma fourth_observed (r : Box forest) :
    Observed fourthView (law 4) (fun T => Tree.raw r 4 (switch T)) (fourthTest r) :=
  (observe fourthView (law 4) (fun T => Tree.raw r 4 (switch T))).choose_spec

lemma fourth_local (hr : Cube r) (hQ : |Q| ≤ 1) (hV : |V| ≤ 1)
    (h : ∀ᵐ T ∂law 4, m < T 0 1 →
      |Tree.raw r 4 (switch T)-ref4 m Q V (fourthView T)| ≤ ρ) :
    ∀ᵐ t ∂μ₄, m < t.1.1 → |fourthTest r t-ref4 m Q V t| ≤ ρ := by
  let g (e : ℝ) (t : Qu) := if m < t.1.1 then ref4 m Q V t - e*ρ else -e
  have hg (e : ℝ) : Test (g e) := by
    refine ⟨(ref4_meas.sub measurable_const).ite
      (measurableSet_lt measurable_const (by fun_prop)) measurable_const,1+|e*ρ|+|e|,?_⟩
    intro t
    unfold g
    split
    · exact (abs_sub _ _).trans (by linarith [ref4_bdd (m:=m) hQ hV t,abs_nonneg e])
    rw [abs_neg]; linarith [abs_nonneg (e*ρ)]
  have ht : ∀ᵐ T ∂law 4, g 1 (fourthView T) ≤ Tree.raw r 4 (switch T) ∧
      Tree.raw r 4 (switch T) ≤ g (-1) (fourthView T) := by
    filter_upwards [h] with T hT
    unfold g
    split_ifs with hm
    · have := abs_le.mp (hT hm)
      constructor <;> linarith
    simpa using abs_le.mp (raw_bd hr 4 (switch T))
  filter_upwards [(fourth_observed r).range read_four ((raw_test hr 4).comp switch_law.measurable) (hg 1) (hg (-1)) ht]
    with t ht he
  simp only [g,ite_eq_left he] at ht
  rw [abs_le]
  constructor <;> linarith

lemma test_form (hr : Cube r) (hu : Bdd u b) (hw : Bdd w d) :
    Replica.form (thirdTest r) (fourthTest r) (Moment.pair u) (Moment.pair w) =
      leadingTerm r u w := by
  have h₃ : law3.eval (thirdTest r) (Moment.pair u) (Moment.pair w) =
      three (Moment.pair r) (Moment.pair u) (Moment.pair w) := by
    let f (t : Tr) := Moment.pair r t.2.1 * Moment.pair u t.1 * Moment.pair w t.2.2
    have hm : Measurable f := ((hr.pair_meas.comp measurable_snd.fst).mul
      (hu.pair_meas.comp measurable_fst)).mul (hw.pair_meas.comp measurable_snd.snd)
    have hp := swap_correct (n:=3) (i:=0) (j:=2) (by decide) (by decide)
    have he := integral_map hp.measurable.aemeasurable (hm.comp triple_meas).aestronglyMeasurable
      (μ:=law 3)
    rw [hp.map_eq] at he
    change (∫ t, f t ∂μ₃) = _
    rw [← read_three.map_eq,integral_map read_three.measurable.aemeasurable hm.aestronglyMeasurable]
    refine he.trans (integral_congr_ae ?_)
    filter_upwards [valid_ae 3] with T h
    simp [f,triple,pick,Equiv.swap_apply_def,h.comm 2 0,h.comm 2 1,h.comm 1 0]
  have h₄ : law4.eval (fourthTest r) (Moment.pair u) (Moment.pair w) =
      four (Tree.raw r 4) (Moment.pair u) (Moment.pair w) := by
    have ht := ((pair_test hu).comp (show Measurable (fun w : Qu => w.1.1) by fun_prop)).mul
      ((pair_test hw).comp measurable_snd)
    have he := (fourth_observed r).integrate read_four ((raw_test hr 4).comp switch_law.measurable) ht
    let g := fun T : Shape => Tree.raw r 4 T * Moment.pair u (T 2 3) * Moment.pair w (T 0 1)
    have hg : Measurable g := by
      unfold g
      have h₁ := raw_meas hr 4
      have h₂ := hu.pair_meas
      have h₃ := hw.pair_meas
      fun_prop
    have hs := integral_map switch_law.measurable.aemeasurable hg.aestronglyMeasurable (μ:=law 4)
    rw [switch_law.map_eq] at hs
    refine Eq.trans ?_ hs.symm
    simpa only [law4,PairLaw.eval,mul_assoc,fourthView,triple,g] using! he.symm
  rw [Replica.form,h₃,h₄,leadingTerm]
  simp [diag,PairLaw.eval,slotProd,axis,Moment.pair]
  rfl


end
end OddSpin.Layer
