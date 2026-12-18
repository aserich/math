module
public import Bethe.Refine
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

/-- A pointed, labelled input. Its measurable structure below forgets
the port name, the endpoint orientation and all unavailable tosses. -/
structure Question (T : Tree) (r : ℕ) where
  x : T.V × Ω
  i : ℕ

namespace Question
variable {u v : T.Question r} {s t : Set (T.Question r)}

def see (D : Scope) (u : T.Question r) := D.view T.random r u.x u.i

def events (T : Tree) (r : ℕ) : Set (Set (T.Question r)) :=
  {s | ∃ D : Scope, ∀ u v : T.Question r, u.see D = v.see D → (u ∈ s ↔ v ∈ s)}

theorem basic (D : Scope) (h : ∀ u v : T.Question r, u.see D = v.see D → (u ∈ s ↔ v ∈ s)) :
    s ∈ events T r := ⟨D,h⟩

theorem univ_mem : Set.univ ∈ events T r :=
  ⟨Scope.plain Paint.blank,fun _ _ _ => Iff.rfl⟩

theorem ring (T : Tree) (r : ℕ) : IsSetRing (events T r) where
  empty_mem := ⟨Scope.plain Paint.blank,fun _ _ _ => Iff.rfl⟩
  union_mem := by
    rintro s t ⟨D,hd⟩ ⟨E,he⟩
    exact ⟨D.join E,fun u v h => or_congr (hd u v ((D.left E).view h))
      (he u v ((D.right E).view h))⟩
  sdiff_mem := by
    rintro s t ⟨D,hd⟩ ⟨E,he⟩
    exact ⟨D.join E,fun u v h => and_congr (hd u v ((D.left E).view h))
      (not_congr (he u v ((D.right E).view h)))⟩

instance : MeasurableSpace (T.Question r) := MeasurableSpace.generateFrom (events T r)

theorem event (hs : s ∈ events T r) : MeasurableSet s :=
  MeasurableSpace.measurableSet_generateFrom hs

theorem visible {A : Type*} [MeasurableSpace A] {f : T.Question r → A}
    (D : Scope) (h : ∀ u v : T.Question r, u.see D = v.see D → f u = f v) :
    Measurable f := fun _ _ => event ⟨D,fun u v he => by simp only [Set.mem_preimage,h u v he]⟩

theorem ask (T : Tree) (r i : ℕ) : Measurable (fun x : T.V × Ω => (⟨x,i⟩ : T.Question r)) := by
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map]
  apply MeasurableSpace.generateFrom_le
  rintro t ⟨D,h⟩
  let f (x : T.V × Ω) := D.view T.random r x i
  let s := {x : T.V × Ω | (⟨x,i⟩ : T.Question r) ∈ t}
  have he : s = f ⁻¹' (f '' s) := by
    ext x
    exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,he⟩ => (h ⟨y,i⟩ ⟨x,i⟩ he).mp hy⟩
  change MeasurableSet s
  rw [he]
  exact (D.view_meas T.random r i) .of_discrete

def weight (u : T.Question r) := T.w u.x.1 u.i
def valid (u : T.Question r) := u.i ∈ T.ports u.x.1

def signal (B : Plan) (u : T.Question r) := B.prob T.random u.x u.i

theorem signal_read (B : Plan) (hr : B.r ≤ r) :
    Measurable (signal (T:=T) (r:=r) B) :=
  visible B.D fun _ _ h => congrArg B.f (B.D.view_smaller h hr)

end Question

/-- All Borel functions of a bounded edge neighbourhood in the
priority order. Values assigned to nonexistent ports are immaterial. -/
def Decision.Reads (F : T.Decision) (r : ℕ) :=
  ∃ g : T.Question r → ℝ, Measurable g ∧ (∀ u, UnitProb (g u)) ∧
    ∀ u, u.valid → g u = F.p u.x u.i

def Decision.Local (F : T.Decision) := ∃ r : ℕ, F.Reads r

end
end Bethe.Tree
