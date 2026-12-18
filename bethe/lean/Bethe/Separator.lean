module
public import Bethe.Reveal

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

theorem subset_mono {X : Type} {f : Finset X → ℝ} [DecidableEq X]
    (h : ∀ A x, x ∉ A → f A ≤ f (insert x A)) : Monotone f := by
  intro A B hab
  suffices ∀ D, f A ≤ f (D ∪ A) by simpa [union_eq_left.mpr hab] using this B
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D _ ih =>
    rw [insert_union]
    by_cases hn : e ∈ D ∪ A
    · rwa [insert_eq_of_mem hn]
    exact ih.trans (h _ _ hn)

theorem geom_bound {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (l R : ℕ) :
    ∑ r ∈ range R, (if l ≤ r then exp (-(η * ((r-l:ℕ):ℝ))) else 0) ≤ 2/η := by
  have hg : exp (-η) ≤ 1 - η/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp η) (show 0 ≤ 1-η/2 by linarith)
    nlinarith only [ht,mul_nonneg hη.le (sub_nonneg.mpr hη')]
  suffices η * (∑ r ∈ range R, (if l ≤ r then exp (-(η * ((r-l:ℕ):ℝ))) else 0))
      ≤ 2*(1-exp (-(η * ((R-l:ℕ):ℝ)))) by
    rw [le_div_iff₀ hη,mul_comm]
    linarith only [this,exp_pos (-(η * ((R-l:ℕ):ℝ)))]
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    by_cases h : l ≤ R
    · rw [ite_eq_left h,show R+1-l=R-l+1 by omega,Nat.cast_add,Nat.cast_one,
        mul_add η _ 1,mul_one,neg_add,exp_add]
      have hh := mul_le_mul_of_nonneg_left hg (exp_pos (-(η * ((R-l:ℕ):ℝ)))).le
      linarith only [hh,ih]
    rw [ite_eq_right h,add_zero,show R+1-l=R-l by omega]
    exact ih

namespace Model
variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {v u : G.V} {r R l : ℕ} {η : ℝ}


def bitMass (A : Finset G.E) : ℝ := A.card

def shellScore (η : ℝ) (v : G.V) (i : G.V) (R : ℕ) (F H A : Finset G.E) :=
  (2*coeff M.c/η) * bitMass A -
    ∑ r ∈ range R, M.view F H (shell v r) (M.clr i) A

def coeffScale (η : ℝ) (v : G.V) (r : ℕ) (e : G.E) :=
  coeff M.c * (if level v e ≤ r then exp (-(η * ((r-level v e:ℕ):ℝ))) else 0)

theorem view_change (hη : 0 < η) (hb : M.AtLeast η) (hi : ¬ G.close v (r+1) i)
    (F H A : Finset G.E) (e : G.E) :
    M.view F H (shell v r) (M.clr i) (insert e A) ≤
      M.view F H (shell v r) (M.clr i) A +
      M.coeffScale η v r e := by
  unfold view coeffScale
  by_cases he : e ∈ shell v r
  · rw [ite_eq_left (level_le he),insert_inter_of_mem he,insert_union]
    exact M.pin_influence hη.le hb he hi sdiff_disjoint _
  have he' : insert e A ∩ shell v r = A ∩ shell v r := by
    ext x; simp only [mem_inter,mem_insert]; grind
  rw [he']
  exact le_add_of_nonneg_right (mul_nonneg M.coeff_pos.le (by split <;> positivity))

theorem shellScore_mono (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η)
    (hi : ¬ G.close v (R+1) i) (F H : Finset G.E) :
    Monotone (M.shellScore η v i R F H) := by
  apply subset_mono
  intro A e he
  have ht := sum_le_sum (s:=range R) (fun r h =>
    M.view_change hη hb (fun ha => hi (ha.mono (Nat.succ_le_succ (mem_range.mp h).le))) F H A e)
  rw [sum_add_distrib] at ht
  have hh : ∑ r ∈ range R, M.coeffScale η v r e ≤ 2 * coeff M.c / η := by
    unfold coeffScale
    rw [← Finset.mul_sum,mul_comm 2, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (geom_bound hη hη' _ _) M.coeff_pos.le
  unfold shellScore bitMass
  rw [card_insert_of_notMem he,Nat.cast_add,Nat.cast_one]
  linarith only [ht,hh]

theorem shellScore_mean (η : ℝ) (v i : G.V) (R : ℕ) (F H K : Finset G.E)
    (h : H ⊆ K) (h' : ∀ r, K ⊆ shell v r ∪ H) :
    (M.law F K).E (M.shellScore η v i R F H) =
      (2*coeff M.c/η) * (M.law F K).E bitMass - R * M.plusMean i F K := by
  unfold shellScore plusMean
  rw [Dist.sub,Dist.left,Dist.sum]
  congr 1
  calc
    _ = ∑ _r ∈ range R, (M.law F K).E (M.clr i) :=
      sum_congr rfl fun r _ => M.tower _ _ _ _ h (h' r)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

/-- Separator estimate in difference-of-conditionals form. Multiplying
by Var(A_e) gives the covariance form, including a deterministic bit. -/
theorem separator (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η)
    (hi : ¬ G.close (G.left e) (R+1) i) (F H : Finset G.E) :
    (R:ℝ) * (M.plusMean i F (insert e H) - M.plusMean i F H) ≤
     (2*coeff M.c/η) * ((M.law F (insert e H)).E bitMass - (M.law F H).E bitMass) := by
  have hh := M.pin_mono e F H (M.shellScore_mono hη hη' hb hi F H)
  rw [M.shellScore_mean η _ _ _ _ _ H (Subset.refl _) (fun _ => subset_union_right),
      M.shellScore_mean η _ _ _ _ _ (insert e H) (subset_insert ..)
        (fun _ => insert_subset (mem_union_left _ (left_shell _ _)) subset_union_right)] at hh
  linarith only [hh]

end Model
end
end Bethe
