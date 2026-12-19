module

public import Capacity.Gates

/-! Schoolbook bit circuits. Every iteration can reuse the previous
partial product or carry. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Logic

variable {U : Type} {S T : Wires U} {x y : U → ℕ} {c : U → Bool} {b n : ℕ}

def word (b : ℕ) (x : U → ℕ) : Wires U := Set.range fun i : Fin b ↦ fun u ↦ digit i.val (x u)
def Ready (S : Wires U) (b : ℕ) (x : U → ℕ) :=
  ∀ i,i < b → Known S (fun u ↦ digit i (x u))

theorem Ready.more (h : Ready S b x) (ht : S ⊆ T) : Ready T b x :=
  fun i hi ↦ Gates.mono (h i hi) ht
theorem Ready.half (h : Ready S (b+1) x) : Ready S b (fun u ↦ x u/2) :=
  fun i hi ↦ h (i+1) (by omega)
theorem Ready.drop (h : Ready S b x) {j : ℕ} (hj : j ≤ b) : Ready S j x :=
  fun i hi ↦ h i (by omega)
theorem ready_word (h : word b x ⊆ S) : Ready S b x :=
  fun i hi ↦ Or.inl (h ⟨⟨i,hi⟩,rfl⟩)
theorem Ready.copy (h : Ready S b x) : Gates S 0 (word b x) := by
  apply Gates.copy
  rintro _ ⟨i,rfl⟩
  exact h i i.isLt
theorem ready_const (k : ℕ) : Ready S b (fun _ ↦ k) :=
  fun _ _ ↦ Gates.const _

theorem add_digit (i : ℕ) (hx : Ready S (i+1) x) (hy : Ready S (i+1) y)
    (hc : Known S c) :
    Gates S (i+1) {fun u ↦ digit i (x u+y u+(c u).toNat)} := by
  induction i generalizing S x y c with
  | zero =>
    simp_rw [← first]
    exact Gates.gate (hx _ (by decide)) (hy _ (by decide)) hc sumBit
  | succ i ih =>
    let k (u : U) := carry (digit 0 (x u)) (digit 0 (y u)) (c u)
    have a : Gates S 1 {k} := Gates.gate (hx _ (by omega)) (hy _ (by omega)) hc carry
    have d := ih (hx.half.more (T:=S ∪ {k}) Set.subset_union_left)
      (hy.half.more Set.subset_union_left) Gates.new
    have he (u : U) : digit (i+1) (x u+y u+(c u).toNat) =
        digit i (x u/2+y u/2+(k u).toNat) := congrArg (digit i) (halves _ _ _)
    simp_rw [he]
    exact (a.seq d).more (by omega)

theorem adder (hx : Ready S b x) (hy : Ready S b y) :
    Gates S (b*b) (word b (fun u ↦ x u+y u)) := by
  have hd (i : Fin b) : Gates S b {fun u ↦ digit i.val (x u+y u)} :=
    (add_digit i.val (hx.drop i.isLt) (hy.drop i.isLt) (Gates.const false)).more i.isLt
  have he := Gates.vector (fun i : Fin b ↦ fun u ↦ digit i.val (x u+y u)) hd
  rw [Fintype.card_fin] at he
  exact he

theorem comparator (hx : Ready S b x) (hy : Ready S b y) (hc : Known S c)
    (ax : ∀ u,x u < 2^b) (ay : ∀ u,y u < 2^b) :
    Gates S b {fun u ↦ decide (x u < y u+(c u).toNat)} := by
  induction b generalizing S x y c with
  | zero =>
    have he (u : U) : decide (x u < y u+(c u).toNat) = c u := by
      have ha := ax u
      have hb := ay u
      rw [show x u = 0 by omega,show y u = 0 by omega]
      cases c u <;> rfl
    simp_rw [he]
    exact Gates.single hc
  | succ b ih =>
    let k (u : U) := borrow (digit 0 (x u)) (digit 0 (y u)) (c u)
    have z : Gates S 1 {k} := Gates.gate (hx _ (by omega)) (hy _ (by omega)) hc borrow
    have d := ih (hx.half.more (T:=S ∪ {k}) Set.subset_union_left)
      (hy.half.more Set.subset_union_left) Gates.new
      (fun u ↦ by have hu := ax u;rw [pow_succ] at hu;omega)
      (fun u ↦ by have hu := ay u;rw [pow_succ] at hu;omega)
    have he (u : U) : decide (x u < y u+(c u).toNat) =
        decide (x u/2 < y u/2+(k u).toNat) := compare _ _ _
    simp_rw [he]
    exact (z.seq d).more (by omega)

theorem masked (hx : Ready S b x) (hc : Known S c) :
    Gates S b (word b (fun u ↦ if c u then x u else 0)) := by
  have hd (i : Fin b) : Gates S 1 {fun u ↦ digit i.val (if c u then x u else 0)} := by
    simp_rw [select]
    exact Gates.gate hc (hx i i.isLt) (Gates.const false) (fun a z _ ↦ a && z)
  have he := Gates.vector _ hd
  rw [Fintype.card_fin,mul_one] at he
  exact he

theorem Ready.double (hx : Ready S b x) : Ready S b (fun u ↦ 2*x u) := by
  rintro (_|i) hi
  · have he (u : U) : digit 0 (2*x u) = false := by simp [digit]
    simp_rw [he];exact Gates.const _
  simp_rw [Logic.double]
  exact hx _ (by omega)

theorem mul_step (a z : ℕ) :
    a*z = (if digit 0 z then a else 0)+2*(a*(z/2)) := by
  have he : z = (digit 0 z).toNat + 2*(z/2) := by rw [low];omega
  calc
    _ = a*((digit 0 z).toNat + 2*(z/2)) := congrArg (a * ·) he
    _ = _ := by cases digit 0 z <;> simp <;> ring

theorem multiplier (hx : Ready S b x) (hy : Ready S n y) (ay : ∀ u,y u < 2^n) :
    Gates S (n*(b+b*b)) (word b (fun u ↦ x u*y u)) := by
  induction n generalizing y with
  | zero =>
    have h (u : U) : y u = 0 := by have := ay u;omega
    simp only [h,mul_zero,zero_mul]
    exact (ready_const 0).copy
  | succ n ih =>
    have a := ih hy.half (fun u ↦ by have hu := ay u;rw [pow_succ] at hu;omega)
    have z := masked hx (hy 0 (by omega))
    have h := a.both z
    let x' (u : U) := if digit 0 (y u) then x u else 0
    let y' (u : U) := x u*(y u/2)
    let T := S ∪ (word b y' ∪ word b x')
    have f : Ready T b x' := ready_word (fun _ he ↦ Or.inr (Or.inr he))
    have g : Ready T b y' := ready_word (fun _ he ↦ Or.inr (Or.inl he))
    have he : (fun u ↦ x u*y u) = (fun u ↦ x' u+2*y' u) := funext fun _ ↦ mul_step _ _
    rw [he]
    exact (h.seq (adder f g.double)).more (by rw [Nat.succ_mul,add_assoc])

end Logic
end
end Capacity

