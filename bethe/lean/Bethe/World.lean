module
public import Bethe.Conditioning
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


/-! A rooted tree law in measured-graph form. The vertices of the tree
at a state o are non-backtracking walks starting there. A change of
root across a port retains the reverse port. Thus even a single state
can represent an infinite regular tree. Port numbers are never data
available to a local observation. Additional marks are permitted on
the state space. Edge reversal is the incidence form of mass transport. -/
structure Tree where
  V : Type
  [ms : MeasurableSpace V]
  μ : Measure V
  [prob : IsProbabilityMeasure μ]
  ports : V → Finset ℕ
  move : V → ℕ → V
  back : V → ℕ → ℕ
  b : V → ℝ
  w : V → ℕ → ℝ
  mp : Measurable ports
  mm : ∀ i, Measurable fun v => move v i
  mr : ∀ i, Measurable fun v => back v i
  mb : Measurable b
  mw : ∀ i, Measurable fun v => w v i
  hb : ∀ v, 0 ≤ b v
  hw : ∀ v i, 0 ≤ w v i
  incidence : ∀ v, ∀ i ∈ ports v, back v i ∈ ports (move v i)
  reverse : ∀ v, ∀ i ∈ ports v, move (move v i) (back v i) = v
  twice : ∀ v, ∀ i ∈ ports v, back (move v i) (back v i) = i
  same : ∀ v, ∀ i ∈ ports v, w (move v i) (back v i) = w v i
  balance : ∀ f : V → ℕ → ℝ≥0∞, (∀ i, Measurable (fun v => f v i)) →
    (∫⁻ v, ∑ i ∈ ports v, f v i ∂μ) =
    (∫⁻ v, ∑ i ∈ ports v, f (move v i) (back v i) ∂μ)

attribute [instance] Tree.ms Tree.prob
attribute [fun_prop] Tree.mp Tree.mm Tree.mr Tree.mb Tree.mw

section
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

theorem meas_select [Countable B] [MeasurableSingletonClass B]
    {f : A → B → C} {g : A → B} (hf : ∀ i, Measurable fun v => f v i) (hg : Measurable g) :
    Measurable (fun v => f v (g v)) := by
  have hm : Measurable fun z : A × B => f z.1 z.2 := measurable_from_prod_countable_left hf
  exact hm.comp (measurable_id.prodMk hg)

theorem meas_discrete [Countable B] [MeasurableSingletonClass B]
    (f : B → C) {x : A → B} (hx : Measurable x) : Measurable (fun v => f (x v)) :=
  (show Measurable f from .of_discrete).comp hx

theorem meas_sum [Countable B] [MeasurableSingletonClass B] [AddCommMonoid C] [MeasurableAdd₂ C]
    {s : A → Finset B} (hs : Measurable s) {f : A → B → C}
    (hf : ∀ i, Measurable (fun v => f v i)) :
    Measurable (fun v => ∑ i ∈ s v, f v i) :=
  meas_select (f:=fun v t => ∑ i ∈ t, f v i) (fun t => Finset.measurable_fun_sum t (fun i _ => hf i)) hs

theorem meas_filter [Countable B] [MeasurableSingletonClass B] {s : A → Finset B} (hs : Measurable s)
    {p : A → B → Prop} (hp : ∀ i, MeasurableSet {v | p v i}) :
    Measurable (fun v => (s v).filter (p v)) := by
  apply measurable_finset_iff.mpr
  intro i
  apply measurableSet_setOfPred.mp
  simp only [mem_filter]
  exact ((measurableSet_mem_finset i).preimage hs).inter (hp i)

theorem int_bound {μ : Measure A} [IsFiniteMeasure μ] {f : A → ℝ} {L : ℝ}
    (hf : Measurable f) (h : ∀ v, |f v| ≤ L) : Integrable f μ :=
  (integrable_const L).mono' hf.aestronglyMeasurable (Eventually.of_forall (fun v =>
    by rw [Real.norm_eq_abs];exact h v))

end

namespace Tree
variable (T : Bethe.Tree) {c W L t s : ℝ} {d k r n : ℕ}


def Bounded (L : ℝ) := 0 ≤ L ∧ (∀ v, T.b v ≤ L) ∧ (∀ v i, T.w v i ≤ L)

def degree (v : T.V) := (T.ports v).card
def Cap (d : ℕ) := ∀ v, T.degree v ≤ d
def FiniteMean := Integrable (fun v => (T.degree v:ℝ)) T.μ

def star {A : Type*} [AddCommMonoid A] (f : T.V → ℕ → A) (v : T.V) := ∑ i ∈ T.ports v, f v i

def flip {A : Type*} (f : T.V → ℕ → A) (v : T.V) (i : ℕ) := f (T.move v i) (T.back v i)

@[fun_prop] theorem mdegree : Measurable T.degree := meas_discrete Finset.card T.mp

theorem mport (i : ℕ) : MeasurableSet {v | i ∈ T.ports v} := (measurableSet_mem_finset i).preimage T.mp

theorem mflip {A : Type*} [MeasurableSpace A] {f : T.V → ℕ → A}
    (hf : ∀ i, Measurable fun v => f v i) (i : ℕ) : Measurable (fun v => T.flip f v i) :=
  meas_select (f:=fun v j => f (T.move v i) j) (fun j => (hf j).comp (T.mm i)) (T.mr i)

theorem mstar {A : Type*} [MeasurableSpace A] [AddCommMonoid A] [MeasurableAdd₂ A]
    {f : T.V → ℕ → A} (hf : ∀ i, Measurable fun v => f v i) : Measurable (T.star f) :=
  meas_sum T.mp hf

theorem star_eq {A : Type*} [AddCommMonoid A] {f g : T.V → ℕ → A} {v : T.V}
    (h : ∀ i ∈ T.ports v, f v i = g v i) : T.star f v = T.star g v :=
  sum_congr rfl h

theorem flip_flip {A : Type*} (f : T.V → ℕ → A) {v : T.V} {i : ℕ} (h : i ∈ T.ports v) :
    T.flip (T.flip f) v i = f v i := by rw [flip,flip,T.reverse v i h,T.twice v i h]

theorem star_bound {f : T.V → ℕ → ℝ} {v : T.V} (h : ∀ i ∈ T.ports v, |f v i| ≤ L) :
    |T.star f v| ≤ T.degree v * L :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul];rfl))

end Tree
end
end Bethe
