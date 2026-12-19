module
public import OddSpin.EdgeLaw

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Splitting an independent mark from a finite product -/
variable {A B : Type} {n : ℕ}

def push (r : A) (v : Fin n → A) : Fin (n+1) → A :=
  Fin.cons (α:=fun _ => A) r v

@[simp] lemma push_head (r : A) (v : Fin n → A) : push r v 0 = r := Fin.cons_zero ..
@[simp] lemma push_tail (r : A) (v : Fin n → A) (i : Fin n) : push r v i.succ = v i :=
  Fin.cons_succ ..

lemma push_const (r : A) :
    push r (fun _ : Fin n => r) = fun _ => r := by
  funext i;cases i using Fin.cases <;> simp

@[fun_prop] lemma push_cont [TopologicalSpace A] [TopologicalSpace B] {r : B → A}
    {v : B → Fin n → A} (hr : Continuous r) (hv : Continuous v) :
    Continuous (fun x => push (r x) (v x)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp only [push_head];exact hr
  | succ i => simp only [push_tail];exact (continuous_apply i).comp hv

variable [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [CompactSpace A]

omit [SecondCountableTopology A] in
lemma cont_int {f : A → ℝ} (hf : Continuous f) {μ : Measure A} [IsFiniteMeasure μ] :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [BorelSpace A] [CompactSpace A] in
lemma int_push (μ : Measure A) [IsProbabilityMeasure μ] (ν : Fin n → Measure A)
    [∀ i, IsProbabilityMeasure (ν i)] {f : (Fin (n+1) → A) → ℝ} :
    (∫ x, f x ∂Measure.pi (push μ ν)) =
      ∫ x : A × (Fin n → A), f (push x.1 x.2) ∂μ.prod (Measure.pi ν) := by
  have : ∀ i, IsProbabilityMeasure (push μ ν i) := by
    intro i;cases i using Fin.cases <;> simp only [push_head,push_tail] <;> infer_instance
  let g (x : A × (Fin n → A)) := f (push x.1 x.2)
  have he := (measurePreserving_piFinSuccAbove (α:=fun _ => A) (push μ ν) 0).integral_comp' g
  have ho : (fun i : Fin n => push μ ν ((0:Fin (n+1)).succAbove i)) = ν := by
    funext i;simp
  have hh (x : Fin (n+1) → A) :
      g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0) x) = f x := by
    apply congrArg f
    change push (x 0) (fun i => x ((0:Fin (n+1)).succAbove i)) = x
    funext i;cases i using Fin.cases <;> simp
  simp only [hh,ho,push_head] at he
  exact he

lemma int_head (μ : Measure A) [IsProbabilityMeasure μ] (ν : Fin n → Measure A)
    [∀ i, IsProbabilityMeasure (ν i)] {f : (Fin (n+1) → A) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂Measure.pi (push μ ν)) =
      ∫ r, ∫ y, f (push r y) ∂Measure.pi ν ∂μ := by
  rw [int_push,integral_prod _ (cont_int (by fun_prop))]

lemma int_tail (μ : Measure A) [IsProbabilityMeasure μ] (ν : Fin n → Measure A)
    [∀ i, IsProbabilityMeasure (ν i)] {f : (Fin (n+1) → A) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂Measure.pi (push μ ν)) =
      ∫ y, ∫ r, f (push r y) ∂μ ∂Measure.pi ν := by
  rw [int_push,integral_prod_symm _ (cont_int (by fun_prop))]

lemma iid_head (μ : ProbabilityMeasure A) {f : (Fin (n+1) → A) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(iid μ (n+1)).toMeasure) =
      ∫ r, ∫ y, f (push r y) ∂(iid μ n).toMeasure ∂μ.toMeasure := by
  simpa only [push_const,iid,ProbabilityMeasure.toMeasure_pi] using int_head μ.toMeasure (fun _ => μ.toMeasure) hf


end
end OddSpin.Layer
