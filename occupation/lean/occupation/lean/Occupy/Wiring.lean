module
public import Occupy.Masks

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {x₁ x₂ : Fin A.n → Bool} {v₁ v₂ : Mask A.m (r+s)} {e : Wire A}

theorem left_ports (A : Batch r s d) :
    Fintype.card (Ports A.n d) = d*A.a+d*A.b := by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Batch.n,mul_comm,mul_add]

theorem right_ports (A : Batch r s d) :
    Fintype.card (Ports A.m (r+s)) = d*A.a+d*A.b := by simp [Ports,A.one,A.zero,Nat.mul_add]

theorem wire_card (A : Batch r s d) :
    Fintype.card (Wire A) = (d*A.a+d*A.b).factorial := by
  let e : Wire A := Fintype.equivOfCardEq ((left_ports A).trans (right_ports A).symm)
  rw [Fintype.card_equiv e,left_ports]

theorem wire_pos (A : Batch r s d) : 0 < (Fintype.card (Wire A):ℝ) := by
  rw [wire_card]; exact_mod_cast Nat.factorial_pos _

def deliver (e : Wire A) (x : Fin A.n → Bool) : Mask A.m (r+s) :=
  fun i j => x (e.symm (i,j)).1
def sol (A : Batch r s d) (e : Wire A) :=
  univ.filter (fun x : Fin A.n → Bool => deliver e x ∈ masks r s A.m)
def Z (A : Batch r s d) (e : Wire A) := ((sol A e).card:ℝ)

@[simp] theorem in_sol : x₁ ∈ sol A e ↔ deliver e x₁ ∈ masks r s A.m := by simp [sol]

theorem deliver_eq :
    deliver e x₁ = v₁ ↔ e ∈ box (row d x₁) (col v₁) := by
  rw [in_box]
  constructor
  · rintro rfl i
    change x₁ (e.symm (e i)).1 = x₁ i.1
    rw [Equiv.symm_apply_apply]
  · intro h
    funext i j
    have hh := h (e.symm (i,j))
    rw [Equiv.apply_symm_apply] at hh
    exact hh.symm

theorem deliver_pop (e : Wire A) (x : Fin A.n → Bool) :
    pop (col (deliver e x)) true = d * pop x true :=
  (pop_congr e (in_box.mp (deliver_eq.mp (rfl : deliver e x = _))) true).symm.trans (row_pop d x true)

theorem sol_bits (P : Params r s d) {x : Fin A.n → Bool} (h : x ∈ sol A e) :
    x ∈ bits (Fin A.n) A.a := by
  have he := mask_pop (in_sol.mp h)
  rw [deliver_pop,← A.one] at he
  exact in_bits.mpr (Nat.eq_of_mul_eq_mul_left P.hd he)

theorem deliver_pair :
    (deliver e x₁ = v₁ ∧ deliver e x₂ = v₂) ↔
      e ∈ box (pair (row d x₁) (row d x₂)) (pair (col v₁) (col v₂)) := by
  simp only [deliver_eq,in_box,pair,Prod.mk.injEq,forall_and]

theorem deliver_off (e : Wire A) (x y : Fin A.n → Bool) :
    off (col (deliver e x)) (col (deliver e y)) = d * off x y :=
  (pop_congr e (in_box.mp (deliver_pair.mp ⟨rfl,rfl⟩))
    (true,false)).symm.trans (row_off d x y)
end
end Occupy
