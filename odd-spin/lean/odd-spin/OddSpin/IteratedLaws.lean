module
public import OddSpin.DenseAtomic

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The compact space of Borel hierarchies
At the thermal cut a probability measure on two points encodes
the conditional magnetization. Higher levels carry arbitrary
probability measures on the following level. -/

open Set OneStep TopologicalSpace

structure NestSpace where
  X : Type
  [top : TopologicalSpace X]
  [ms : MeasurableSpace X]
  [borel : BorelSpace X]
  [metric : MetrizableSpace X]
  [compact : CompactSpace X]

attribute [instance] NestSpace.top NestSpace.ms NestSpace.borel NestSpace.metric NestSpace.compact

def NestSpace.next (P : NestSpace) : NestSpace :=
  letI : MeasurableSpace (ProbabilityMeasure P.X) := _root_.borel _
  { X := ProbabilityMeasure P.X, borel := ⟨rfl⟩ }

def nest : List ℝ → NestSpace
  | [] => { X := Bool }
  | _::ms => (nest ms).next

abbrev Nested (ms : List ℝ) := (nest ms).X

def unroll {ms : List ℝ} {m : ℝ} (x : Nested (m::ms)) :
    ProbabilityMeasure (Nested ms) := x

def injectMark : {ms : List ℝ} → Spin ms → Nested ms
  | [], x => atom x
  | _::_, x => atoms injectMark (kids x)

lemma inject_dense (ms : List ℝ) : DenseRange (injectMark (ms:=ms)) := by
  induction ms with
  | nil => exact fun x => subset_closure ⟨leaf x,rfl⟩
  | cons m ms ih =>
    have h := atoms_dense ih
    intro x
    have hh : range (atoms (injectMark (ms:=ms))) ⊆ range (injectMark (ms:=m::ms)) :=
      by rintro _ ⟨w,rfl⟩; exact ⟨node m w,rfl⟩
    exact closure_mono hh (h (unroll x))

def nestedTest : {ms : List ℝ} → Shape → Team → Nested ms → ℝ
  | [], _, S, x => ∏ _i ∈ S, sign x
  | m::ms,T,S,x =>
    ∏ A ∈ parts T m S, ∫ z : Nested ms, nestedTest T A z ∂(unroll x).toMeasure

lemma test_injection {ms : List ℝ} (T : Shape) (S : Team) (x : Spin ms) :
    nestedTest T S (injectMark x) = test x T S (fun _ => sign) := by
  induction ms generalizing S with
  | nil => rfl
  | cons m ms ih =>
    rw [nestedTest,test]
    refine Finset.prod_congr rfl fun A _ => ?_
    change (∫ z, nestedTest T A z ∂(atoms (injectMark (ms:=ms)) (kids x)).toMeasure) = _
    rw [atoms_avg]
    exact Law.congr _ fun _ => ih _ _

lemma nested_continuous (ms : List ℝ) (T : Shape) (S : Team) :
    Continuous (nestedTest (ms:=ms) T S) := by
  induction ms generalizing S with
  | nil => exact continuous_of_discreteTopology (α:=Bool)
  | cons m ms ih =>
    simp only [show nestedTest (ms:=m::ms) T S = (fun x =>
      ∏ A ∈ parts T m S, ∫ z : Nested ms, nestedTest T A z ∂(unroll x).toMeasure) from
        funext fun _ => nestedTest.eq_2 ..]
    refine continuous_finsetProd _ fun A _ => ?_
    have h : Continuous (unroll (m:=m) (ms:=ms)) := continuous_id
    exact ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp h
      (BoundedContinuousFunction.mkOfCompact ⟨_,ih A⟩)


end
end OddSpin.Layer
