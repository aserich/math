module
public import Occupy.Pairs
public import Occupy.SecondBound

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {x₁ x₂ : Fin A.n → Bool} {v₁ v₂ : Mask A.m (r+s)} {e : Wire A}

theorem pairN_div (hj : j ∈ support A) :
    (pairN A j:ℝ) / Fintype.card (Wire A) / (firstZ A)^2 = W A j := by
  obtain ⟨ha,hb⟩ := in_support.mp hj
  have ha' := Nat.mul_le_mul_left d ha
  have hb' := Nat.mul_le_mul_left d hb
  have hu : 0 < (((d*A.a).choose (d*j)):ℝ) := by exact_mod_cast Nat.choose_pos ha'
  have hv : 0 < (((d*A.b).choose (d*j)):ℝ) := by exact_mod_cast Nat.choose_pos hb'
  have hw : 0 < (pairSize (d*A.a) (d*A.b) (d*j):ℝ) := by
    unfold pairSize
    exact_mod_cast Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have := comb_pos A.a A.b
  have := comb_pos (d*A.a) (d*A.b)
  have := comb_pos r s
  rw [wire_card,← pairSize_split ha' hb',pairN,Batch.n,W,rowLaw,rowLaw,colLaw,firstZ]
  push_cast
  field_simp

theorem pair_average (P : Params r s d) (A : Batch r s d) (f : ℕ → ℝ) :
    av univ (fun e => ∑ x ∈ sol A e, ∑ y ∈ sol A e, f (off x y)) / (firstZ A)^2 =
      ∑ j ∈ support A, W A j * f j := by
  rw [av,card_univ,pair_sum P,Finset.sum_div,Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  rw [← pairN_div hj]
  ring

theorem E_Y_sq (P : Params r s d) (A : Batch r s d) :
    av univ (fun e => (Y A e)^2) = secondZ A := by
  have hh := pair_average P A (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  simp only [Y,div_pow,av_div,Z,secondZ]
  simp only [sq]
  simpa only [sq] using hh
end
end Occupy
