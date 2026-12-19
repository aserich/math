-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import TiltedSite

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {p L : ℕ}

/-- A physical clause with the distinguished input left open. -/
def arm (θ : Interaction (p+1)) (j : Fin (p+1)) (s : Fin p → Source L) :
    Block (L+1) where
  α := (i : Fin p) → (s i).α
  T := KernelTower.pi _ (fun i => (s i).T)
  A w t := θ (join j t (fun i => (s i).V (FinitePath.proj _ w i)))

omit [Fintype κ] [Nonempty κ] in
lemma arm_cost {S : Point L} (h : Firm S) (s : Fin p → Source L)
    (F : Table κ p) (e : κ) (j : Fin (p+1)) :
    value (act S (arm (F e) j s)) = value (feed S F (test j s,e)) := by
  rw [← sub_left_inj (a := value S)]
  rw [act_gain,feed_exact h]
  exact splice j (F e) L (seeing h).T S.V (fun i => (s i).T)
    (fun i => (s i).V) (gridExponents L) (gridExponents_pos L)
    (gridExponents_last L) (seeing h).inside (fun i => (s i).inside)

abbrev Physical (κ : Type) (L p : ℕ) := (Fin p → Source L) × κ

def expand (F : Table κ p) (j : Fin (p+1)) :
    Point L → List (Physical κ L p) → Point L
  | S, [] => S
  | S, a::xs => expand F j (act S (arm (F a.2) j a.1)) xs

def surrogate (j : Fin (p+1)) (a : Physical κ L p) : Message κ L p := (test j a.1, a.2)

omit [Fintype κ] [Nonempty κ] in
lemma expand_cost {S : Point L} (h : Firm S) (F : Table κ p)
    (j : Fin (p+1)) (xs : List (Physical κ L p)) :
    value (expand F j S xs) = value (stack F S (xs.map (surrogate j))) := by
  induction xs generalizing S with
  | nil => rfl
  | cons a xs ih =>
    let x := arm (F a.2) j a.1
    let y := atom F (surrogate j a)
    let w := bundle F (xs.map (surrogate j))
    rw [expand,ih (h.act x),List.map_cons,stack,← act_bundle,← act_bundle]
    exact (act_comm S x w).same.trans ((arm_cost (h.act w) a.1 F a.2 j).trans (act_comm S y w).same.symm)

omit [Fintype κ] [Nonempty κ] in
lemma raw_test {S : Point L} (h : Firm S) (F : Table κ p) (v : control L p)
    (e : κ) (j : Fin (p+1)) (xs : List (Physical κ L p)) :
    value (expand F j (feed S F (v,e)) xs) =
      value (stack F S ((v,e)::xs.map (surrogate j))) :=
  expand_cost (h.act (atom F (v,e))) _ _ _

#print axioms expand_cost

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
