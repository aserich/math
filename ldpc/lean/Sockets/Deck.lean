module
public import Sockets.TensorVariance

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y : Type} {t : X → Y} {x y z : X} {g h : Equiv.Perm X} {a b C : ℝ}

def preserving (t : X → Y) : Subgroup (Equiv.Perm X) where
  carrier := {g | ∀ x, t (g x) = t x}
  one_mem' := fun _ => rfl
  mul_mem' {g h} hg hh := fun i => (hg (h i)).trans (hh i)
  inv_mem' {g} hg := fun i => (show t (g⁻¹ i) = t i by
    simpa using (hg (g⁻¹ i)).symm)

abbrev Deck (t : X → Y) := ↥(preserving t)

instance deckFinite [Fintype X] (t : X → Y) : Fintype (Deck t) := by
  classical
  exact Fintype.ofFinite _

abbrev shuffle [Fintype X] (t : X → Y) : Dist (Deck t) := Dist.uniform _

theorem keeps (e : Deck t) (x : X) : t (e.val x) = t x := e.property x

@[simp] theorem deck_one (x : X) : (1 : Deck t).val x = x := rfl
theorem deck_mul (e h : Deck t) (x : X) : (e*h).val x = e.val (h.val x) := rfl

@[simp] theorem deck_inv (e : Deck t) (x : X) : e⁻¹.val (e.val x) = x := e.val.left_inv x
@[simp] theorem deck_inv' (e : Deck t) (x : X) : e.val (e⁻¹.val x) = x := e.val.right_inv x

theorem deck_ext {e h : Deck t} (he : ∀ i, e.val i = h.val i) : e = h :=
  Subtype.ext (Equiv.ext he)

variable [DecidableEq X]

theorem swap_preserves (he : t x = t y) (i : X) : t (Equiv.swap x y i) = t i := by
  by_cases h : i = x
  · rw [h,Equiv.swap_apply_left,he]
  by_cases g : i = y
  · rw [g,Equiv.swap_apply_right,he]
  rw [Equiv.swap_apply_of_ne_of_ne h g]

def trade (he : t x = t y) : Deck t := ⟨Equiv.swap x y,swap_preserves he⟩

@[simp] theorem trade_first (he : t x = t y) : (trade he).val x = y := Equiv.swap_apply_left _ _
@[simp] theorem trade_last (he : t x = t y) : (trade he).val y = x := Equiv.swap_apply_right _ _
theorem trade_off (he : t x = t y) (hx : z ≠ x) (hy : z ≠ y) : (trade he).val z = z :=
  Equiv.swap_apply_of_ne_of_ne hx hy

@[simp] theorem trade_same (he : t x = t y) : trade he * trade he = 1 := by
  refine deck_ext fun z => ?_
  rw [deck_mul,deck_one]
  by_cases hx : z = x
  · rw [hx,trade_first,trade_last]
  by_cases hy : z = y
  · rw [hy,trade_last,trade_first]
  rw [trade_off he hx hy,trade_off he hx hy]

theorem trade_inv (he : t x = t y) : (trade he)⁻¹ = trade he :=
  inv_eq_of_mul_eq_one_right (trade_same he)

section
variable {G : Type} [Group G] [Fintype G]

theorem mean_right (z : G) (f : G → ℝ) :
    (Dist.uniform G).E (fun i => f (i*z)) = (Dist.uniform G).E f :=
  Dist.uniform_comp (Equiv.mulRight z) f

theorem mean_left (z : G) (f : G → ℝ) :
    (Dist.uniform G).E (fun i => f (z*i)) = (Dist.uniform G).E f :=
  Dist.uniform_comp (Equiv.mulLeft z) f

theorem mean_inv (f : G → ℝ) :
    (Dist.uniform G).E (fun i => f i⁻¹) = (Dist.uniform G).E f :=
  Dist.uniform_comp (Equiv.inv G) f

end
end
end Sockets

