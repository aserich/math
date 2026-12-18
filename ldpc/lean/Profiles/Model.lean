module
public import Profiles.Erase
public import Profiles.Capacity

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

structure Slots (T : Type) where
  degree : ℕ
  tag : Fin degree → T

/-- A type includes all publicly visible features of a variable or check. -/
structure Owner (T Q : Type) [Fintype Q] (b : ℝ) extends Slots T where
  prior : Selection.Dist Q
  obs : Report Q
  ok : Block obs.rate b

structure Check (T Q : Type) (b : ℝ) extends Slots T where
  obs : Report (Fin degree → Q)
  ok : Block obs.rate b

def useOwner (a : Owner T Q b) (x : X) := Report.read (fun z : X → Q => z x) a.obs
def useCheck (r : Check T Q b) (f : Fin r.degree → X) :=
  Report.read (fun z : X → Q => z ∘ f) r.obs

abbrev Places {X : Type} (r : Y → Check T Q b) := ∀ j, Fin (r j).degree → X

variable {Z W : Type}

omit [Fintype Q] in
theorem shared_check {r s : Check T Q b} (he : r = s) (v : I → X) (w : I → Z)
    {f : Fin r.degree → X} {g : Fin s.degree → Z}
    (h : ∀ i, ∃ t, f i = v t ∧ ∀ j : Fin s.degree, j.val = i.val → g j = w t) :
    ∃ C : Report (I → Q),
      useCheck r f = Report.read (fun z => z ∘ v) C ∧
      useCheck s g = Report.read (fun z => z ∘ w) C := by
  subst s
  choose e he hh using h
  have hc : f = v ∘ e := funext he
  have hd : g = w ∘ e := funext fun i => hh i i rfl
  subst f; subst g
  exact ⟨useCheck r e,rfl,rfl⟩

namespace Quantity
variable [Fintype X] [DecidableEq X] [Fintype Y]
  (q : Quantity) (a : X → Owner T Q b) (r : Y → Check T Q b)

def fixed (f : Places (X := X) r) :=
  q.pay (joint (fun x => (a x).prior))
    ((∏ x, useOwner (a x) x) * ∏ j, useCheck (r j) (f j))

theorem fixed_bound (f : Places (X := X) r) :
    |q.fixed a r f| ≤ 4*b*((Fintype.card X:ℝ) + Fintype.card Y) := by
  let e (Z : Type) : Empty ↪ Z := ⟨Empty.elim,Function.injective_of_subsingleton _⟩
  have h := q.retain (joint fun x => (a x).prior) (fun x => useOwner (a x) x)
    (fun j => useCheck (r j) (f j))
    (fun i => (a i).ok.map _) (fun j => (r j).ok.map _) (e X) (e Y)
  simpa [fixed,empty] using h

/-- Cost of ignoring all observations outside a common finite experiment. -/
theorem submodel [Fintype I] [DecidableEq I] [Fintype J] (f : Places (X := X) r)
    (v : I ↪ X) (w : J ↪ Y) (D : J → Report (I → Q))
    (h : ∀ j, useCheck (r (w j)) (f (w j)) = Report.read (fun z => z ∘ v) (D j)) :
    |q.fixed a r f - q.pay (joint fun i => (a (v i)).prior)
      ((∏ i, useOwner (a (v i)) i) * ∏ j, D j)| ≤
        4*b*((Fintype.card X:ℝ) - Fintype.card I + (Fintype.card Y - (Fintype.card J:ℝ))) := by
  have ht := q.retain (joint fun x => (a x).prior) (fun x => useOwner (a x) x)
    (fun j => useCheck (r j) (f j))
    (fun i => (a i).ok.map _) (fun j => (r j).ok.map _) v w
  have hv := read_part (fun x => (a x).prior) v ((∏ i, useOwner (a (v i)) i) * ∏ j, D j) q
  rw [map_mul,map_prod,map_prod] at hv
  simp_rw [h] at ht
  simp only [Function.comp_def] at hv ht
  rw [← hv]
  exact ht

end Quantity

end
end Profiles

