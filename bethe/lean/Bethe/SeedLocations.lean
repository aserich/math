module
public import Bethe.SeedCharge

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Reveal Reveal.Schedule
variable {T : Tree} {I A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]


/-- Local experiments in a common countable coordinate set. Each
coordinate is located at a vertex or edge. At the root, none denotes
the root itself and some i the direction to the coordinate (including
the edge at port i). Reverse views relabel inputs by a permutation.
The two directions point at each other precisely for a seed of that edge.
The conditions are also sufficient if some inputs are at infinity. -/
structure SeedSystem (T : Tree) (I : Type) {A : Type} [MeasurableSpace A] (ν : Measure A)
    [IsProbabilityMeasure ν] where
  orders : Field T.V I A
  spin : Output T.V I A Bool
  edge : ℕ → Output T.V I A Obs
  place : T.V → I → Option ℕ
  mp : ∀ k a, MeasurableSet {v | place v k = a}
  valid : ∀ v k i, place v k = some i → i ∈ T.ports v
  perm : T.V → ℕ → Equiv.Perm I
  back : ∀ v, ∀ i ∈ T.ports v, perm (T.move v i) (T.back v i) = (perm v i).symm
  point : ∀ v, ∀ i ∈ T.ports v, ∀ k, place v k = some i ∨
    place (T.move v i) (perm v i k) = some (T.back v i)
  onEdge : T.V → ℕ → Set I
  mo : ∀ i k, MeasurableSet {v | k ∈ onEdge v i}
  on_iff : ∀ v, ∀ i ∈ T.ports v, ∀ k, k ∈ onEdge v i ↔ place v k = some i ∧
    place (T.move v i) (perm v i k) = some (T.back v i)
  agrees : ∀ v, ∀ i ∈ T.ports v, ∀ᵐ z ∂copies I ν,
    (orders.plan v).Agrees (orders.plan (T.move v i)) (perm v i) z
  left : ∀ v, ∀ i ∈ T.ports v, ∀ z, ((edge i).f v z).1.1 = spin.f v z
  right : ∀ v, ∀ i ∈ T.ports v, ∀ z, ((edge i).f v z).1.2 =
    spin.f (T.move v i) (rename (perm v i) z)
  symmetric : ∀ v, ∀ i ∈ T.ports v, ∀ z, ((edge i).f v z).2 =
    ((edge (T.back v i)).f (T.move v i) (rename (perm v i) z)).2

namespace SeedSystem
variable (J : SeedSystem T I ν)


def here (v : T.V) := {k | J.place v k = none}
def inside (v : T.V) (i : ℕ) := {k | J.place v k ≠ some i}

def vertex (v : T.V) := J.spin.charge ν J.orders v (J.here v)
def bond (v : T.V) (i : ℕ) := (J.edge i).charge ν J.orders v (J.onEdge v i)
def arm (v : T.V) (i : ℕ) := J.spin.charge ν J.orders v (J.inside v i)
def nodeH (v : T.V) := J.spin.entropy ν v
def edgeH (v : T.V) (i : ℕ) := (J.edge i).entropy ν v

theorem node_m : Measurable J.nodeH := J.spin.entropy_m _
theorem edge_m (i : ℕ) : Measurable fun v => J.edgeH v i := (J.edge i).entropy_m _

variable [Countable I]
theorem vertex_m : Measurable J.vertex :=
  J.spin.charge_m ν J.orders (s:=J.here) (fun k => J.mp k none)

theorem bond_m (i : ℕ) : Measurable fun v => J.bond v i :=
  (J.edge i).charge_m ν J.orders (s:=fun v => J.onEdge v i) (J.mo i)

theorem arm_m (i : ℕ) : Measurable fun v => J.arm v i :=
  J.spin.charge_m ν J.orders (s:=fun v => J.inside v i)
    (fun k => (J.mp k (some i)).compl)

end SeedSystem
end
end Bethe.Tree
