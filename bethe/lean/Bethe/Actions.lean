module
public import Bethe.Support
public import Bethe.Regret
public import Bethe.MarkedTree

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


structure Actions (c : ℝ) where
  X : Type
  [fin : Fintype X]
  [order : LinearOrder X]
  [bot : OrderBot X]
  label : X → ℝ
  mono : Monotone label
  ok : ∀ a, Allowed c (label a)

attribute [instance] Actions.fin Actions.order Actions.bot

namespace Actions
variable {T S : Tree} {c W ε : ℝ} {d k r n : ℕ} {Q : Palette} (A : Actions c)
  {v : T.V} {u : S.V}


instance nonempty : Nonempty A.X := ⟨⊥⟩
instance distNE : Nonempty (Dist A.X) := ⟨Dist.uniform _⟩

def pair (w : ℝ) (x y : A.X) := K c w (A.label x) (A.label y)

theorem symm (hc : 0 < c) {w : ℝ} (hw : 0 ≤ w) (x y : A.X) :
    A.pair w x y = A.pair w y x := K_symm hc hw ((A.ok x).unit hc) ((A.ok y).unit hc)

theorem attractive (hc : 0 < c) {w : ℝ} (hw : 0 ≤ w) :
    Attractive (Support.pair (A.pair w)) := by
  have hr (x y : Bool → A.X) (h1 : x true ≤ y true) :
      Support.pair (A.pair w) x + Support.pair (A.pair w) y ≤
      Support.pair (A.pair w) (x ⊔ y) + Support.pair (A.pair w) (x ⊓ y) := by
    simp only [Support.pair,Pi.sup_apply,Pi.inf_apply,sup_eq_right.mpr h1,inf_eq_left.mpr h1]
    rcases le_total (x false) (y false) with h2|h2
    · rw [sup_eq_right.mpr h2,inf_eq_left.mpr h2,add_comm]
    rw [sup_eq_left.mpr h2,inf_eq_right.mpr h2,add_comm (A.pair _ (y true) (x false))]
    exact K_monge hc hw ((A.ok _).unit hc) ((A.ok _).unit hc) ((A.ok _).unit hc)
      ((A.ok _).unit hc) (A.mono h1) (A.mono h2)
  intro x y
  rcases le_total (x true) (y true) with h|h
  · exact hr x y h
  rw [add_comm,sup_comm,inf_comm];exact hr y x h

def split (w : ℝ) (p q : Dist A.X) (a : A.X) := Support.payment (A.pair w) p q a

def transfer (T : Tree) (p : T.V → Dist A.X) (x : T.V → A.X) (v : T.V) (i : ℕ) :=
  A.split (T.w v i) (p v) (p (T.move v i)) (x v)

def payoff (T : Tree) (p : T.V → Dist A.X) (v : T.V) (a : A.X) :=
  site c (T.b v) (A.label a) + T.star (A.transfer T p (fun _ => a)) v

def bound (d : ℕ) (W : ℝ) := log 2 + W + |log c| + d * Support.size A.X W

theorem transfer_flip (p : T.V → Dist A.X) (x : T.V → A.X) {i : ℕ} (hi : i ∈ T.ports v) :
    T.flip (A.transfer T p x) v i =
    A.split (T.w v i) (p (T.move v i)) (p v) (x (T.move v i)) := by
  rw [Tree.flip,transfer,T.same v i hi,T.reverse v i hi]

theorem transfer_le (hc : 0 < c) (p : T.V → Dist A.X) (x : T.V → A.X) {i : ℕ} (hi : i ∈ T.ports v) :
    T.edge c (A.label ∘ x) v i ≤ A.transfer T p x v i + T.flip (A.transfer T p x) v i := by
  rw [A.transfer_flip _ _ hi]
  exact Support.pay_upper (A.attractive hc (T.hw v i)) (A.symm hc (T.hw v i)) _ _ _ _

def draw (T : Tree) (p : T.V → Dist A.X) (z : ℝ) (v : T.V) := (p v).draw z

theorem transfer_eq (hc : 0 < c) (p : T.V → Dist A.X) {z : ℝ} (hz : z ≤ 1)
    {i : ℕ} (hi : i ∈ T.ports v) :
    T.edge c (A.label ∘ A.draw T p z) v i =
    A.transfer T p (A.draw T p z) v i + T.flip (A.transfer T p (A.draw T p z)) v i := by
  rw [A.transfer_flip _ _ hi]
  exact Support.pay_sharp (A.symm hc (T.hw v i)) (p v) (p (T.move v i)) hz

theorem transfer_abs (hc : 0 < c) (hW : T.Bounded W) (p : T.V → Dist A.X) (x : T.V → A.X)
    (v : T.V) (i : ℕ) : |A.transfer T p x v i| ≤ Support.size A.X W :=
  Support.pay_abs (H:=A.pair (T.w v i)) (fun a b => K_abs hc (T.hw _ _) (hW.2.2 v i)
    (A.ok a) (A.ok b)) _ _ _

theorem payoff_abs (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (p : T.V → Dist A.X) (v : T.V) (a : A.X) : |A.payoff T p v a| ≤ A.bound d W := by
  apply (abs_add_le _ _).trans
  refine add_le_add (site_abs (T.hb _) (hW.2.1 _) ((A.ok _).unit hc) _) ?_
  refine (T.star_bound (f:=A.transfer T p fun _ => a)
    (fun i _ => A.transfer_abs hc hW p _ v i)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd v) (by have := hW.1;unfold Support.size;positivity)

end Actions
end
end Bethe
