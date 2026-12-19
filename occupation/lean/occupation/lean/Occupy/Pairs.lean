module
public import Occupy.Bias

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {x₁ x₂ : Fin A.n → Bool} {v₁ v₂ : Mask A.m (r+s)} {e : Wire A}

def both (A : Batch r s d) (x y : Fin A.n → Bool) :=
  univ.filter (fun e : Wire A => x ∈ sol A e ∧ y ∈ sol A e)

theorem both_card (hx : x₁ ∈ bits (Fin A.n) A.a) (hy : x₂ ∈ shell x₁ A.a j) :
    (both A x₁ x₂).card =
      ((r+s).choose r)^A.m * (coeff r s A.m (d*j) * pairSize (d*A.a) (d*A.b) (d*j)) := by
  let U := masks r s A.m
  let V (u : Mask A.m (r+s)) := U.filter (fun v => off (col u) (col v) = d*j)
  have he : Set.MapsTo (fun e : Wire A => deliver e x₁) ↑(both A x₁ x₂) ↑U :=
    fun _ h => in_sol.mp (mem_filter.mp h).2.1
  rw [card_eq_sum_card_fiberwise he,← masks_card,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun u hu => ?_
  have hg : Set.MapsTo (fun e : Wire A => deliver e x₂)
      ↑((both A x₁ x₂).filter (fun e => deliver e x₁ = u)) ↑(V u) := by
    intro e h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨in_sol.mp (mem_filter.mp h).2.2,?_⟩
    rw [← h',deliver_off,(in_shell.mp hy).2]
  rw [card_eq_sum_card_fiberwise hg,← mask_shell hu,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hv,hj⟩ := mem_filter.mp hv
  rw [← double_card hx hy hu hv hj]
  apply congrArg Finset.card
  ext e
  rw [mem_filter,mem_filter,← deliver_pair]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · rintro ⟨h,g⟩
    exact ⟨⟨mem_filter.mpr ⟨mem_univ _,in_sol.mpr (h.symm ▸ hu),
              in_sol.mpr (g.symm ▸ hv)⟩,h⟩,g⟩

theorem pair_exchange (P : Params r s d) (A : Batch r s d) (f : ℕ → ℝ) :
    ∑ e, ∑ x ∈ sol A e, ∑ y ∈ sol A e, f (off x y) =
      ∑ x ∈ bits (Fin A.n) A.a, ∑ y ∈ bits (Fin A.n) A.a,
        ((both A x y).card:ℝ) * f (off x y) := by
  simp_rw [fun e : Wire A => sol_eq P e,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have g (e : Wire A) : (if deliver e x ∈ masks r s A.m then
      ∑ y ∈ bits (Fin A.n) A.a, if deliver e y ∈ masks r s A.m then f (off x y) else 0
      else 0) = ∑ y ∈ bits (Fin A.n) A.a,
        if x ∈ sol A e ∧ y ∈ sol A e then f (off x y) else 0 := by
    by_cases h : x ∈ sol A e <;> simp only [← in_sol,h,true_and,false_and,ite_true,ite_false,sum_const_zero]
  simp_rw [g]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

def pairN (A : Batch r s d) (j : ℕ) :=
  A.n.choose A.a * (A.a.choose j * A.b.choose j) * (((r+s).choose r)^A.m *
     (coeff r s A.m (d*j) * pairSize (d*A.a) (d*A.b) (d*j)))

theorem pair_sum (P : Params r s d) (A : Batch r s d) (f : ℕ → ℝ) :
    ∑ e, ∑ x ∈ sol A e, ∑ y ∈ sol A e, f (off x y) =
      ∑ j ∈ support A, (pairN A j:ℝ) * f j := by
  rw [pair_exchange P]
  let S := bits (Fin A.n) A.a
  let G (j : ℕ) := ((A.a.choose j * A.b.choose j:ℕ):ℝ) *
    ((((r+s).choose r)^A.m *
      (coeff r s A.m (d*j) * pairSize (d*A.a) (d*A.b) (d*j)):ℕ):ℝ) * f j
  have he (x : Fin A.n → Bool) (hx : x ∈ S) :
      ∑ y ∈ S, ((both A x y).card:ℝ) * f (off x y) = ∑ j ∈ support A, G j := by
    have hg (y) (hy : y ∈ S) : off x y ∈ support A :=
      in_support.mpr (off_le (Fintype.card_fin A.n) (in_bits.mp hx) (in_bits.mp hy))
    rw [← sum_fiberwise_of_maps_to hg]
    refine sum_congr rfl fun j _ => ?_
    unfold G
    rw [← shell_card (Fintype.card_fin A.n) (in_bits.mp hx),mul_assoc,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro y hy
    rw [both_card hx hy,(in_shell.mp hy).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_sum]
  unfold S
  rw [bits_card,Fintype.card_fin]
  apply sum_congr rfl
  intro j _
  simp only [pairN,G,Nat.cast_mul,mul_assoc]
end
end Occupy
