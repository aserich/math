module
public import Occupy.PairLaw
public import Occupy.Overlap

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {x₁ x₂ : Fin A.n → Bool} {v₁ v₂ : Mask A.m (r+s)} {e : Wire A}

def liftBit {I : Type} (x : I → Bool) : I → ℝ := fun i => if x i then 1 else 0
def freq (r s : ℕ) := (r:ℝ)/(r+s:ℝ)
theorem mismatch_real {I : Type} [Fintype I] (x y : I → Bool) :
    mismatch (liftBit x) (liftBit y) = (off x y:ℝ) := by
  rw [mismatch,off,pop,← sum_boole]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy,liftBit,pair]

theorem freq_mul (P : Params r s d) (A : Batch r s d) :
    (A.n:ℝ) * freq r s = A.a := by
  have hd := P.hd
  have hr := P.hr
  apply mul_left_cancel₀ (show (d:ℝ) ≠ 0 by positivity)
  rw [← mul_assoc,A.size,A.ones,freq]
  field_simp

theorem typical_diff (P : Params r s d) (A : Batch r s d) (j : ℕ) :
    diff A j = -((d:ℝ)/A.m) * (typical (Fin A.n) (freq r s) - j) := by
  have := P.hr
  have := A.hm
  rw [typical,Fintype.card_fin,freq_mul P,diff,loc,neg_mul,mul_sub,
    ← mul_assoc,div_mul_eq_mul_div,A.ones]
  unfold freq mid
  field_simp
  ring

theorem diff_sign (P : Params r s d) (e : Wire A) :
    ∑ x ∈ sol A e, ∑ y ∈ sol A e, diff A (off x y) ≤ 0 := by
  let X := fun x : ↥(sol A e) => liftBit x.val
  have hw (x : ↥(sol A e)) : ∑ i, X x i = (Fintype.card (Fin A.n):ℝ)*freq r s := by
    rw [Fintype.card_fin,freq_mul P]
    unfold X liftBit
    rw [sum_boole]
    exact_mod_cast in_bits.mp (sol_bits P x.property)
  have he := overlap X (freq r s) hw
  simp only [X,mismatch_real] at he
  simp_rw [typical_diff P A,← mul_sum]
  apply mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
  rw [← sum_attach]
  simp_rw [← sum_attach (sol A e) (fun y => typical (Fin A.n) (freq r s) - (off _ y:ℝ))]
  rw [← univ_eq_attach,he]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem weighted_sign (P : Params r s d) (A : Batch r s d) : firstDiff A ≤ 0 := by
  unfold firstDiff
  simp_rw [mul_comm (diff A _)]
  rw [← pair_average P A (diff A),av]
  exact div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun _ _ => diff_sign P _) (by positivity))
    (sq_nonneg _)

/-- The normalized second moment of the actual number of solutions. -/
theorem wiring_second_upper (P : Params r s d) (sub : (d:ℝ) < critical r s)
    (hx : secondLimit r s d < x) :
    ∀ᶠ A in large r s d, av univ (fun e => (Y A e)^2) < x := by
  filter_upwards [sum_W_bound P sub hx] with X h
  rw [E_Y_sq P X]
  exact h (weighted_sign P X)
end
end Occupy
