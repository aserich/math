module

public import Capacity.Cones

/-! A direct two-column construction. Right multiplication makes the
first edge of a walk recoverable from a single integer direction. -/
@[expose] public section
namespace Capacity.Lift
open scoped Fin.CommRing Fin.IntCast Fin.NatCast
noncomputable section

abbrev Col (N : ℕ) := Fin N × Fin N
abbrev Mat (N : ℕ) := Col N × Col N
variable {N : ℕ} [NeZero N]
def hit (g : Mat N) (u : Col N) : Col N :=
  (g.1.1*u.1+g.1.2*u.2, g.2.1*u.1+g.2.2*u.2)
abbrev Space (N : ℕ) [NeZero N] := {g : Mat N // Function.Injective (hit g)}

def unit : Space N :=
  ⟨((1,0),(0,1)),by intro u v h;simpa [hit] using h⟩
instance : Nonempty (Space N) := ⟨unit⟩
instance : Fintype (Space N) := by classical unfold Space; infer_instance

def right (c : Fin N) (v : Col N) : Col N := (c*v.1+v.2,v.1-c*(c*v.1+v.2))
def left (c : Fin N) (v : Col N) : Col N := (c*(v.1-c*v.2)+v.2,v.1-c*v.2)

theorem invol (c : Fin N) : Function.Involutive (left c) := by
  intro v
  apply Prod.ext <;> simp only [left] <;> ring

theorem rev (c : Fin N) : Function.Involutive (right c) := by
  intro v
  apply Prod.ext <;> simp only [right] <;> ring

theorem mat_hit (c : Fin N) (g : Mat N) (u : Col N) :
    hit (right c g.1,right c g.2) u = hit g (left c u) := by
  apply Prod.ext <;> simp only [hit,right,left] <;> ring

def walk (c : Fin N) (g : Space N) : Space N := ⟨(right c g.val.1,right c g.val.2),by
  intro u v h
  rw [mat_hit,mat_hit] at h
  exact (invol c).injective (g.property h)⟩

theorem rev_walk (c : Fin N) : Function.Involutive (walk c) := by
  intro g
  apply Subtype.ext
  exact Prod.ext (rev _ _) (rev _ _)

def test (g : Space N) (x y : ℤ) := hit g.val ((x:Fin N),(y:Fin N))
theorem walk_test (c : ℤ) (g : Space N) (x y : ℤ) :
    test (walk c g) x y = test g (c*(x-c*y)+y) (x-c*y) := by
  unfold test walk
  dsimp only
  rw [mat_hit]
  simp only [left,Int.cast_add,Int.cast_mul,Int.cast_sub]

theorem test_inj (g : Space N) {x y x' y' : ℤ} {b : ℕ}
    (hn : 2*b < N) (h : box b x y) (h' : box b x' y')
    (he : test g x y = test g x' y') : x = x' ∧ y = y' := by
  have hh := g.property he
  exact ⟨small_cast hn h.1 h'.1 (congrArg Prod.fst hh),
    small_cast hn h.2 h'.2 (congrArg Prod.snd hh)⟩

variable {C : Type} [Fintype C]
def cone (r : ℕ) (g : Space N) (c : C) : Set (Space N) :=
  {h | ∃ x y : ℤ, box (base C^r) x y ∧ angle c x y ∧ test h 1 0 = test g x y}

theorem one_box (C : Type) [Fintype C] (r : ℕ) : box (base C^r) 1 0 := by
  have hh : 1 ≤ base C^r := Nat.one_le_pow _ _ base_pos
  exact ⟨by rw [abs_one];omega, by rw [abs_zero];omega⟩

theorem one_step (r : ℕ) (g : Space N) (c : C) :
    walk (slope c) g ∈ cone (r+1) g c := by
  refine ⟨_,_,box_next c (one_box C r),?_,walk_test _ _ _ _⟩
  simp [angle]

theorem next_step (r : ℕ) (g : Space N) (c d : C) (h : c ≠ d) :
    cone r (walk (slope c) g) d ⊆ cone (r+1) g c := by
  rintro h' ⟨x,y,hb,ha,he⟩
  exact ⟨_,_,box_next c hb,angle_next h ha,he.trans (walk_test _ _ _ _)⟩

theorem away {r : ℕ} (hr : 2*base C^r < N) (g : Space N) (c : C) : g ∉ cone r g c := by
  rintro ⟨x,y,hb,ha,he⟩
  exact ha.1 (test_inj g hr hb (one_box C r) he.symm).2

theorem apart {r : ℕ} (hr : 2*base C^r < N) (g : Space N) (c d : C) (h : c ≠ d) :
    Disjoint (cone r g c) (cone r g d) := by
  rw [Set.disjoint_left]
  rintro u ⟨x,y,hb,ha,he⟩ ⟨x',y',hb',ha',he'⟩
  obtain ⟨rfl,rfl⟩ := test_inj g hr hb hb' (he.symm.trans he')
  exact h (unique ha ha')

theorem room {r n : ℕ} (hr : r ≤ n) : 2*base C^r < modulus C n :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right base_pos hr))

def cover (C : Type) [Fintype C] (n R : ℕ) [NeZero R] : Cover C n where
  G := Space (modulus C n) × Fin R
  dg := Classical.typeDecidableEq _
  go c g := (walk (slope c) g.1,g.2)
  turn _c _g := Prod.ext (rev_walk _ _) rfl
  branch r g c := {h | h.1 ∈ cone r g.1 c}
  tip _r _g _c := one_step _ _ _
  inside r g c d ne _ h := next_step r g.1 c d ne h
  away hr g c h := away (room hr) g.1 c h
  apart hr g c d ne := Set.disjoint_left.mpr fun _ h h' ↦
    Set.disjoint_left.mp (apart (room hr) g.1 c d ne) h h'

theorem size (C : Type) [Fintype C] (n R : ℕ) [NeZero R] :
    R ≤ Fintype.card (cover C n R).G ∧
    Fintype.card (cover C n R).G ≤ modulus C n^4*R := by
  change R ≤ Fintype.card (Space (modulus C n) × Fin R) ∧
    Fintype.card (Space (modulus C n) × Fin R) ≤ _
  rw [Fintype.card_prod,Fintype.card_fin]
  refine ⟨Nat.le_mul_of_pos_left _ Fintype.card_pos,Nat.mul_le_mul_right _ ?_⟩
  refine (Fintype.card_le_of_injective (fun m : Space (modulus C n) ↦ m.val)
    Subtype.val_injective).trans_eq ?_
  simp only [Mat,Col,Fintype.card_prod,Fintype.card_fin]
  ring

end
end Capacity.Lift

