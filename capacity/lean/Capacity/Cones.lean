module

public import Capacity.Local

/-! Small finite lifts with separated nonbacktracking branches.
A branch may contain extra vertices. Only inclusion and disjointness matter. -/
@[expose] public section
namespace Capacity
noncomputable section

structure Cover (C : Type) (n : ℕ) where
  G : Type
  [fg : Fintype G]
  [dg : DecidableEq G]
  [ng : Nonempty G]
  go : C → G → G
  turn : ∀ c, Function.Involutive (go c)
  branch : ℕ → G → C → Set G
  tip : ∀ r g c, go c g ∈ branch (r+1) g c
  inside : ∀ r g c d, c ≠ d → branch r (go c g) d ⊆ branch (r+1) g c
  away : ∀ {r}, r ≤ n → ∀ g c, g ∉ branch r g c
  apart : ∀ {r}, r ≤ n → ∀ g c d, c ≠ d → Disjoint (branch r g c) (branch r g d)

attribute [instance] Cover.fg Cover.dg Cover.ng

namespace Cover

variable {C : Type} {n : ℕ} (H : Cover C n)
@[simp] theorem turn_go (c : C) (g : H.G) : H.go c (H.go c g) = g := H.turn c g

def sector (r : ℕ) (g : H.G) (fromEdge : C) : Set H.G :=
  {h | h = g ∨ ∃ d,fromEdge ≠ d ∧ h ∈ H.branch r g d}

theorem extend (r : ℕ) (g : H.G) (c : C) :
    H.sector r (H.go c g) c ⊆ H.branch (r+1) g c := by
  rintro h (he | ⟨d,hcd,hb⟩)
  · exact he.symm ▸ H.tip _ _ _
  exact H.inside _ _ _ _ hcd hb

end Cover

namespace Lift

variable {C : Type} [Fintype C]
def slope (c : C) : ℤ := 4*((Fintype.equivFin C c).val+1:ℤ)
def bound (C : Type) [Fintype C] := 4*(Fintype.card C+1)
def base (C : Type) [Fintype C] := (bound C+2)^2
def modulus (C : Type) [Fintype C] (n : ℕ) := 2*base C^n+1
instance (n : ℕ) : NeZero (modulus C n) := ⟨Nat.succ_ne_zero _⟩

theorem base_pos : 0 < base C := by unfold base; positivity
theorem slope_size (c : C) : |slope c| ≤ (bound C:ℤ) := by
  have ht := (Fintype.equivFin C c).isLt
  unfold slope bound
  rw [abs_of_nonneg (by positivity)]
  omega

theorem spread {c d : C} (h : c ≠ d) : 4 ≤ |slope c - slope d| := by
  have he : (Fintype.equivFin C c).val ≠ (Fintype.equivFin C d).val :=
    fun hu ↦ h ((Fintype.equivFin C).injective (Fin.ext hu))
  unfold slope
  rw [le_abs]
  omega

def angle (c : C) (x y : ℤ) := y ≠ 0 ∧ |x-slope c*y| ≤ |y|
def box (b : ℕ) (x y : ℤ) := |x| ≤ (b:ℤ) ∧ |y| ≤ (b:ℤ)

theorem leaves {c d : C} (h : c ≠ d) {x y : ℤ} (ha : angle d x y) :
    |y| < |x-slope c*y| := by
  have h1 := mul_le_mul_of_nonneg_right (spread h) (abs_nonneg y)
  rw [← abs_mul, sub_mul, abs_sub_comm] at h1
  have h2 := abs_sub_le (slope d*y) x (slope c*y)
  rw [abs_sub_comm _ x] at h2
  linarith only [h1,h2,ha.2,abs_pos.mpr ha.1]

theorem unique {c d : C} {x y : ℤ} (hc : angle c x y) (hd : angle d x y) : c = d := by
  by_contra he
  exact (leaves he hd).not_ge hc.2

theorem angle_next {c d : C} (h : c ≠ d) {x y : ℤ} (ha : angle d x y) :
    angle c (slope c*(x-slope c*y)+y) (x-slope c*y) := by
  have he := leaves h ha
  exact ⟨abs_pos.mp ((abs_nonneg _).trans_lt he),by rw [add_sub_cancel_left];exact he.le⟩

theorem box_next (c : C) {x y : ℤ} {r : ℕ} (hb : box (base C^r) x y) :
    box (base C^(r+1)) (slope c*(x-slope c*y)+y) (x-slope c*y) := by
  let b := ((base C^r:ℕ):ℤ)
  let a := (bound C:ℤ)
  have hn : 0 ≤ a := by unfold a; positivity
  have hp : 0 ≤ b := by unfold b; positivity
  have hy : |x - slope c*y| ≤ (a+1)*b := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,add_mul,one_mul,add_comm]
    exact add_le_add (mul_le_mul (slope_size c) hb.2 (abs_nonneg _) hn) hb.1
  have he : ((base C^(r+1):ℕ):ℤ) = (a+2)^2*b := by
    rw [pow_succ',Nat.cast_mul]
    simp [base,a,b]
  unfold box
  rw [he]
  refine ⟨(abs_add_le _ _).trans ?_,hy.trans ?_⟩
  · rw [abs_mul]
    refine (add_le_add (mul_le_mul (slope_size c) hy (abs_nonneg _) hn) hb.2).trans ?_
    change a*((a+1)*b)+b ≤ _
    nlinarith only [hp,mul_nonneg hn hp]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hp

open scoped Fin.CommRing Fin.IntCast Fin.NatCast in
theorem small_cast {N b : ℕ} [NeZero N] (hn : 2*b < N)
    {x y : ℤ} (hx : |x| ≤ (b:ℤ)) (hy : |y| ≤ (b:ℤ))
    (h : (x:Fin N) = (y:Fin N)) : x = y := by
  have ht : (↑(x-y).natAbs:Fin N) = 0 := by
    rcases Int.natAbs_eq (x-y) with he|he
    · have hh := congrArg (fun z : ℤ ↦ (z:Fin N)) he
      simp only [Int.cast_sub,h,sub_self,Int.cast_natCast] at hh
      exact hh.symm
    have hh := congrArg (fun z : ℤ ↦ (z:Fin N)) he
    simp only [Int.cast_sub,h,sub_self,Int.cast_neg,Int.cast_natCast,eq_neg_iff_add_eq_zero,
      zero_add] at hh
    exact hh
  have hb : (x-y).natAbs < N := by
    rw [abs_le] at hx hy
    omega
  by_contra he
  exact hb.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr he))
    (Fin.natCast_eq_zero.mp ht))

end Lift
end
end Capacity

