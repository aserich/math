module
public import OddSpin.PartitionLaw
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section



/-! # Sampling with and without replacement -/

open Finset
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]

omit [NeZero N] in
lemma expect_pi (f : I → Fin N → ℝ) :
    (𝔼 g : I → Fin N, ∏ i, f i (g i)) = ∏ i, (𝔼 u, f i u) := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum,
    prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

lemma two_points {i j : I} (h : i ≠ j) (x : Fin N) :
    (𝔼 g : I → Fin N, if g i = x ∧ g j = x then (1:ℝ) else 0) = (1/(N:ℝ))^2 := by
  let f : I → Fin N → ℝ := fun l y => if l=i ∨ l=j then if y=x then 1 else 0 else 1
  have he (g : I → Fin N) :
      ∏ l, f l (g l) = if g i = x ∧ g j = x then (1:ℝ) else 0 := by
    rw [← prod_subset (s₁:={i,j}) (Finset.subset_univ _) (fun l _ hl => by simpa [f] using
      (show (if l = i ∨ l = j then if g l = x then (1:ℝ) else 0 else 1) = 1 from
        ite_eq_right (by simpa using hl)))]
    simp [prod_insert (show i ∉ ({j} : Finset I) by simp [h]),f,ite_and]
    split_ifs <;> rfl
  simp_rw [← he,expect_pi]
  rw [← prod_subset (s₁:={i,j}) (Finset.subset_univ _) (fun l _ hl => by
    have hu : ¬ (l=i ∨ l=j) := by simpa using hl
    simp [f,hu])]
  simp [prod_insert (show i ∉ ({j} : Finset I) by simp [h]),f,Fintype.expect_eq_sum_div_card,sq]

def pairHit (g : I → Fin N) (i j : I) : ℝ :=
  if i ≠ j ∧ g i = g j then 1 else 0

omit [Fintype I] [NeZero N] in
lemma pairHit_nonneg (g : I → Fin N) (i j : I) : 0 ≤ pairHit g i j := by
  unfold pairHit
  split <;> norm_num

lemma pairHit_bound (i j : I) : (𝔼 g : I → Fin N, pairHit g i j) ≤ 1/(N:ℝ) := by
  by_cases h : i=j
  · simp [h,pairHit]
  have he (g : I → Fin N) :
      pairHit g i j = ∑ x, if g i = x ∧ g j = x then (1:ℝ) else 0 := by
    rw [sum_eq_single (g i)]
    · simp [pairHit,h,eq_comm]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  simp_rw [he,expect_sum_comm,two_points h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  field_simp
  exact le_rfl

def bad (g : I → Fin N) : ℝ := ∑ i, ∑ j, pairHit g i j

omit [NeZero N] in
lemma bad_nonneg (g : I → Fin N) : 0 ≤ bad g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pairHit_nonneg _ _ _

omit [NeZero N] in
lemma bad_ge {g : I → Fin N} (h : ¬ Function.Injective g) : 1 ≤ bad g := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hne⟩ := h
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j, pairHit g i j)
    (fun _ _ => sum_nonneg fun _ _ => pairHit_nonneg _ _ _) (Finset.mem_univ i))
  exact le_trans (by simp [pairHit,hne,he] : 1 ≤ pairHit g i j)
    (single_le_sum (f:=pairHit g i) (fun _ _ => pairHit_nonneg _ _ _) (Finset.mem_univ j))

lemma bad_le : (𝔼 g : I → Fin N, bad g) ≤ (Fintype.card I:ℝ)^2 / N := by
  simp_rw [bad,expect_sum_comm]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => pairHit_bound (N:=N) i j).trans ?_
  simp [sq,mul_assoc,div_eq_mul_inv]

lemma two_draws {z : ℝ} {f : (I → Fin N) → (I → Fin N) → ℝ}
    (hb : ∀ g k, |f g k - z| ≤ 2)
    (he : ∀ g k, Function.Injective g → Function.Injective k → f g k = z) :
    |(𝔼 g, 𝔼 k, f g k) - z| ≤ 4 * (Fintype.card I:ℝ)^2 / N := by
  have hu (g k : I → Fin N) : |f g k - z| ≤ 2 * bad g + 2 * bad k := by
    by_cases hg : Function.Injective g
    · by_cases hk : Function.Injective k
      · rw [he g k hg hk,sub_self,abs_zero]; linarith [bad_nonneg g,bad_nonneg k]
      · linarith [hb g k,bad_ge hk,bad_nonneg g]
    · linarith [hb g k,bad_ge hg,bad_nonneg k]
  calc
    _ = |𝔼 g, 𝔼 k, (f g k - z)| := by simp_rw [expect_sub_distrib,Fintype.expect_const]
    _ ≤ 𝔼 g, 𝔼 k, (2 * bad g + 2 * bad k) :=
      (abs_expect_le _ _).trans (expect_le_expect fun g _ =>
        (abs_expect_le _ _).trans (expect_le_expect fun k _ => hu _ _))
    _ ≤ _ := by
      simp_rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
      rw [mul_div_assoc]
      linarith [bad_le (I:=I) (N:=N)]


end
end OddSpin.Tree
