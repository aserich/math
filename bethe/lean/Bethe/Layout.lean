module
public import Bethe.PatternTree
public import Bethe.Requests
public import Bethe.Allocations
public import Bethe.Sample

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

abbrev Layout {r : ℕ} (A : Pattern r) (C : Config) := ↥(C.layouts A.deg)

namespace Layout
variable {r : ℕ} {A : Pattern r} {C : Config} (X : Layout A C) {W c : ℝ} {D : Data W} {P : Paint}

def loc := X.val

theorem inj : Function.Injective X.loc := (mem_filter.mp X.property).2.1
theorem degree (v : A.Node) : C.deg (X.loc v) = A.deg v :=
  (mem_filter.mp X.property).2.2 v

def pin (v : A.Node) (i : ℕ) (h : i < A.deg v) : C.Stub := ⟨X.loc v,⟨i,X.degree v ▸ h⟩⟩

theorem pin_eq {v u : A.Node} {i j : ℕ} {hv : i < A.deg v} {hu : j < A.deg u}
    (h : X.pin v i hv = X.pin u j hu) : v = u ∧ i = j :=
  ⟨X.inj (congrArg Sigma.fst h),congrArg (fun s : C.Stub => s.2.val) h⟩

def request : Request C A.Link where
  a e := X.pin (A.fromNode e) (A.outPort e) (A.plug_lt e)
  b e := X.pin e.val (A.inPort e) (A.socket_lt e)
  ia := fun _ _ h => A.out_inj (X.pin_eq h).1 (X.pin_eq h).2
  ib := fun _ _ h => Subtype.ext (X.pin_eq h).1
  apart := fun _ _ h => A.out_ne (X.pin_eq h).1 (X.pin_eq h).2

def start (b : Bool) := X.loc (A.base b)
def fieldSet (P : Paint) (W : ℝ) : Set (C.V → Mark W) :=
  cyl X.loc (fun v => ink P (A.info v).site)
def edgeSet (P : Paint) (W : ℝ) (σ : C.Wire) : Set (C.E → Mark W) :=
  cyl (fun e => σ.edge (X.request.a e)) (fun e => ink P (A.info e.val).bond)

/-- A pair of sampled roots exhibits these two disjoint marked neighborhoods
on the specified vertices, using exactly the prescribed stubs. -/
def event (P : Paint) (W : ℝ) : Set (C.Pair W) :=
  {z | X.request.holds z.1.1 ∧ z.1.2.1 ∈ X.fieldSet P W ∧
       z.1.2.2 ∈ X.edgeSet P W z.1.1 ∧ z.2 = X.start}

theorem colors_meas (P : Paint) (W : ℝ) :
    MeasurableSet {ω : C.Sample W | X.request.holds ω.1 ∧ ω.2 ∈
      X.fieldSet P W ×ˢ X.edgeSet P W ω.1} := by
  refine slices_meas (fun σ => ?_)
  change MeasurableSet {z : C.Colors W | X.request.holds σ ∧
    z ∈ X.fieldSet P W ×ˢ X.edgeSet P W σ}
  by_cases h : X.request.holds σ
  · simp only [h,true_and,Set.ofPred_mem_eq]
    exact (cyl_meas _ (fun _ => ink_meas ..)).prod (cyl_meas _ (fun _ => ink_meas ..))
  simp [h]

theorem event_eq (P : Paint) (W : ℝ) :
    X.event P W =
      {ω : C.Sample W | X.request.holds ω.1 ∧ ω.2 ∈
        X.fieldSet P W ×ˢ X.edgeSet P W ω.1} ×ˢ {X.start} := by
  ext; simp [event,and_assoc]

theorem event_meas (P : Paint) (W : ℝ) : MeasurableSet (X.event P W) := by
  rw [X.event_eq]
  exact (X.colors_meas P W).prod (measurableSet_singleton _)

end Layout
end
end Bethe.CM
