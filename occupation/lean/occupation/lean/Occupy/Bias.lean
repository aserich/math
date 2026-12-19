module
public import Occupy.Average
public import Occupy.ColorCount

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {x₁ x₂ : Fin A.n → Bool} {v₁ v₂ : Mask A.m (r+s)} {e : Wire A}

def Y (A : Batch r s d) (e : Wire A) := Z A e / firstZ A

theorem wire_ne (A : Batch r s d) : (univ : Finset (Wire A)).Nonempty :=
  card_pos.mp (by rw [card_univ,wire_card]; exact Nat.factorial_pos _)

theorem bits_ne (A : Batch r s d) : (bits (Fin A.n) A.a).Nonempty :=
  card_pos.mp (by rw [bits_card,Fintype.card_fin]; exact Nat.choose_pos (Nat.le_add_right _ _))

theorem masks_ne (r s m : ℕ) : (masks r s m).Nonempty :=
  card_pos.mp (by rw [masks_card]; exact Nat.pow_pos (Nat.choose_pos (Nat.le_add_right _ _)))

theorem sol_eq (P : Params r s d) (e : Wire A) :
    sol A e = (bits (Fin A.n) A.a).filter (fun x => deliver e x ∈ masks r s A.m) := by
  ext x
  rw [mem_filter,← in_sol]
  exact ⟨fun h => ⟨sol_bits P h,h⟩,And.right⟩

theorem Z_sum (P : Params r s d) (e : Wire A) (f : Wire A → ℝ) :
    Z A e * f e = ∑ x ∈ bits (Fin A.n) A.a, ∑ v ∈ masks r s A.m,
      if e ∈ box (row d x) (col v) then f e else 0 := by
  simp only [← deliver_eq,sum_ite_eq]
  rw [← sum_filter,← sol_eq P,sum_const,nsmul_eq_mul,Z]

theorem bias_sum (P : Params r s d) (A : Batch r s d) (f : Wire A → ℝ) :
    ∑ e, Z A e * f e = ∑ x ∈ bits (Fin A.n) A.a, ∑ v ∈ masks r s A.m,
      ∑ e ∈ box (row d x) (col v), f e := by
  simp_rw [fun e => Z_sum P e f]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [sum_ite_mem,univ_inter]

theorem firstZ_card (A : Batch r s d) :
    firstZ A * Fintype.card (Wire A) =
      ((bits (Fin A.n) A.a).card:ℝ) * (masks r s A.m).card *
      ((d*A.a).factorial * (d*A.b).factorial:ℝ) := by
  rw [firstZ,wire_card,← factorial_split,bits_card,Fintype.card_fin,Batch.n,masks_card]
  push_cast
  have := comb_pos (d*A.a) (d*A.b)
  field_simp

theorem E_Z (P : Params r s d) (A : Batch r s d) : av univ (Z A) = firstZ A := by
  rw [av,card_univ,div_eq_iff (wire_pos A).ne',firstZ_card]
  have h := bias_sum P A (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  rw [h]
  have h0 (x) (hx : x ∈ bits (Fin A.n) A.a) :
      ∑ v ∈ masks r s A.m, ((box (row d x) (col v)).card:ℝ) =
        (masks r s A.m).card*((d*A.a).factorial * (d*A.b).factorial:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro v hv
    rw [single_card hx hv,Nat.cast_mul]
  rw [sum_congr rfl h0,sum_const,nsmul_eq_mul,mul_assoc]

theorem E_Y (P : Params r s d) (A : Batch r s d) : av univ (Y A) = 1 := by
  unfold Y
  rw [av_div,E_Z P,div_self (firstZ_pos A).ne']

theorem bias (P : Params r s d) (A : Batch r s d) (f : Wire A → ℝ) :
    av univ (fun e => Y A e * f e) =
      av (bits (Fin A.n) A.a) (fun x => av (masks r s A.m)
        (fun v => av (box (row d x) (col v)) f)) := by
  have h0 (x) (hx : x ∈ bits (Fin A.n) A.a) :
      (∑ v ∈ masks r s A.m, av (box (row d x) (col v)) f) =
        (∑ v ∈ masks r s A.m, ∑ e ∈ box (row d x) (col v), f e) /
          ((d*A.a).factorial * (d*A.b).factorial:ℝ) := by
    rw [sum_div]
    exact sum_congr rfl fun v hv => by rw [av,single_card hx hv,Nat.cast_mul]
  unfold av at h0
  simp only [Y,div_mul_eq_mul_div]
  rw [av_div,av,card_univ,bias_sum P, av]
  unfold av
  simp only [← sum_div]
  rw [sum_congr rfl h0,← sum_div]
  rw [div_div, mul_comm _ (firstZ A),firstZ_card]
  ring
end
end Occupy
