module

public import Capacity.Design

/-! Rounding a positive target vector. Two extra punctures per sender
before flooring suffice for termination and bit rounding. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

theorem large_nat (x : ℝ) (k : ℕ) : ∃ n : ℕ,k ≤ n ∧ x ≤ n := by
  obtain ⟨m,hm⟩ := exists_nat_gt x
  exact ⟨m+k,Nat.le_add_left _ _,hm.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))⟩

theorem share_loss_many (h m : ℕ) {r ε : ℝ} (hε : 0 ≤ ε) (hr : r ≤ ((h:ℝ)+1)*ε) :
    r - (m:ℝ)*ε ≤ share h ^ m * r := by
  have he : r-ε ≤ share h*r := by
    unfold share
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    have hn := mul_le_mul_of_nonneg_left ih (share_range h).1
    have hu := mul_le_mul_of_nonneg_right (share_range h).2.le
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hε)
    push_cast
    linarith

namespace MAC
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
  [∀ i,Fintype (X i)] (R : ι → ℝ)

def Degree (X : ι → Type) [∀ i,Fintype (X i)] (R : ι → ℝ) (d : ℕ) :=
  ∀ i,(Fintype.card (X i):ℝ)+1 ≤ d * R i

omit [DecidableEq ι] in
theorem degree_exists (hR : ∀ i, 0 < R i) :
    ∃ d : ℕ, 0 < d ∧ Degree X R d := by
  choose v hv using fun i ↦ exists_nat_gt (((Fintype.card (X i):ℝ)+1)/R i)
  let d := (∑ i,v i)+1
  refine ⟨d,Nat.succ_pos _,fun i ↦ (div_le_iff₀ (hR i)).mp ?_⟩
  refine (hv i).le.trans (Nat.cast_le.mpr ?_)
  exact (single_le_sum (f:=v) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans (Nat.le_succ _)

omit [DecidableEq ι] in
theorem allowance {ρ : ℝ} (hR : ∀ i,0 < R i) (hρ : 0 < ρ) :
    ∃ h : ℕ, ∀ S : Finset ι,total R S + ρ/2 ≤
      share h ^ (Fintype.card ι+1)*(total R S+ρ) := by
  let ε := ρ/(2*((Fintype.card ι:ℝ)+1))
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨h,hh⟩ := exists_nat_gt ((total R univ+ρ)/ε)
  refine ⟨h,fun S ↦ ?_⟩
  have ha : total R S ≤ total R univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ (hR i).le)
  have hc : total R S + ρ ≤ ((h:ℝ)+1)*ε := by
    linarith only [ha,(div_lt_iff₀ he).mp hh,he]
  have hb : ((Fintype.card ι:ℝ)+1)*ε = ρ/2 := by unfold ε;field_simp
  have hu := share_loss_many h (Fintype.card ι+1) he.le hc
  push_cast at hu
  linarith only [hu,hb]

def quota (B : ℕ) (d : ℕ) (hd : 0 < d) : Layout ι :=
  ⟨d,hd,fun i ↦ ⌊(B:ℝ)*R i⌋₊+2,fun _ ↦ by omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem quota_low (B d : ℕ) (hd : 0 < d) (i : ι) :
    (B:ℝ)*R i+1 ≤ (quota R B d hd).k i := by
  simp only [quota,Nat.cast_add,Nat.cast_ofNat]
  linarith only [Nat.lt_floor_add_one ((B:ℝ)*R i)]

omit [DecidableEq ι] in
theorem quota_high {ρ : ℝ} (hR : ∀ i,0 < R i) (B d : ℕ) (hd : 0 < d)
    (hB : 2*(Fintype.card ι:ℝ)+10 ≤ B*(ρ/2)) (S : Finset ι) :
    (∑ i ∈ S,((quota R B d hd).k i:ℝ)) + 10 ≤ (B:ℝ)*(total R S+ρ/2) := by
  have he (i : ι) : ((quota R B d hd).k i:ℝ) ≤ B*R i+2 := by
    simp only [quota,Nat.cast_add,Nat.cast_ofNat]
    exact add_le_add_left (Nat.floor_le (mul_nonneg (by positivity) (hR i).le)) _
  have hx := sum_le_sum (s:=S) (fun i _ ↦ he i)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hx
  have hy : (S.card:ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ S
  unfold total
  linarith only [hx,hy,hB]

omit [Fintype ι] [DecidableEq ι] in
theorem labels_enough {B d h : ℕ} (hd : 0 < d) (hg : Degree X R d)
    (hh : h ≤ B) (i : ι) :
    (h+1)*Fintype.card (Track X (Fin B) i) ≤ 2^(quota R B d hd).n i := by
  have he : B+B*Fintype.card (X i) ≤ (quota R B d hd).n i := by
    rw [Layout.n,show (quota R B d hd).d = d from rfl]
    have hu := mul_le_mul_of_nonneg_left (hg i) (Nat.cast_nonneg (α:=ℝ) B)
    have ht := mul_le_mul_of_nonneg_right (quota_low R B d hd i) (Nat.cast_nonneg (α:=ℝ) d)
    have hp : (0:ℝ) ≤ d := by positivity
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith only [ht,hu,hp]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [Fintype.card_fun,Fintype.card_fin,pow_add,mul_comm B,pow_mul]
  exact Nat.mul_le_mul (Nat.succ_le_of_lt (hh.trans_lt Nat.lt_two_pow_self))
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le B)

end MAC
end
end Capacity

