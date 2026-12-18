module
public import Bethe.Shell

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph Channel
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {v u : G.V} {r R l : ℕ} {η : ℝ}

def clr (i : G.V) (A : Finset G.E) := G.color M.c M.b A i

theorem clr_allowed (i : G.V) (A : Finset G.E) : Allowed M.c (M.clr i A) :=
  color_allowed M.hc M.hb A i
theorem clr_mono (i : G.V) : Monotone (M.clr i) := fun _ _ => color_mono M.hc M.hb _

def AtLeast (η : ℝ) := ∀ i, η ≤ M.b i

theorem clr_tail (i : G.V) (A : Finset G.E) {t : ℝ} (ht : t ≤ ∑ z ∈ G.comp A i, M.b z) :
    1 - M.clr i A ≤ M.c * exp (-t) := by
  let s := ∑ z ∈ G.comp A i, M.b z
  have he : 1 - M.clr i A = M.c / (exp s + M.c) :=
    (eq_div_iff (show exp s + M.c ≠ 0 by have := M.hc;positivity)).mpr (spin_down M.hc s)
  rw [he,exp_neg,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left M.hc.le (exp_pos _) ((exp_le_exp.mpr ht).trans
    (le_add_of_nonneg_right M.hc.le))

theorem clr_bound (hη : 0 ≤ η) (hb : M.AtLeast η) (hk : l ≤ (G.comp A i).card) :
    1 - M.clr i A ≤ M.c * exp (-(η*l)) := by
  apply M.clr_tail
  have hh := sum_le_sum (s:=G.comp A i) (fun j _ => hb j)
  rw [sum_const,nsmul_eq_mul,mul_comm] at hh
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hη).trans hh

def tail (η : ℝ) (v : G.V) (r : ℕ) (e : G.E) := M.c * exp (-(η * ((r-level v e:ℕ):ℝ)))

theorem tail_pos (η : ℝ) (v : G.V) (r : ℕ) (e : G.E) : 0 < M.tail η v r e :=
  mul_pos M.hc (exp_pos _)

theorem clr_influence (hη : 0 ≤ η) (hb : M.AtLeast η) (he : e ∈ shell v r)
    (hi : ¬ G.close v (r+1) i) (A : Finset G.E) :
    M.clr i (insert e A) ≤ M.clr i A + M.tail η v r e := by
  by_cases h : i ∈ G.comp A (G.left e) ∪ G.comp A (G.right e)
  · have hs : r-level v e < (G.comp A i).card := by
      rcases mem_union.mp h with h|h
      · exact shell_far he hi (Or.inl rfl) (mem_comp.mp h).symm
      exact shell_far he hi (Or.inr rfl) (mem_comp.mp h).symm
    exact (M.clr_allowed i _).2.trans (sub_le_iff_le_add'.mp (M.clr_bound hη hb hs.le))
  unfold clr color
  rw [comp_insert_of_outside h]
  exact le_add_of_nonneg_right (M.tail_pos ..).le

theorem clr_change (hη : 0 ≤ η) (hb : M.AtLeast η) (he : e ∈ shell v r)
    (hu : G.touch e u) (hB : Disjoint B (shell v r)) (A : Finset G.E) :
    M.clr u (B ∪ A) ≤ M.clr u A + M.tail η v r e := by
  by_cases hs : (G.comp A u).card ≤ r-level v e
  · unfold clr color
    rw [shell_small he hu hs hB]
    exact le_add_of_nonneg_right (M.tail_pos ..).le
  exact (M.clr_allowed _ _).2.trans (sub_le_iff_le_add'.mp (M.clr_bound hη hb (le_of_not_ge hs)))

theorem clr_both (hη : 0 ≤ η) (hb : M.AtLeast η) (he : e ∈ shell v r)
    (hu : G.touch e u) (hB : Disjoint B (shell v r)) (ha : ¬ G.conn A (G.left e) (G.right e))
    (hc : G.conn (B ∪ A) (G.left e) (G.right e)) :
    1 - M.clr u A ≤ M.tail η v r e := by
  apply M.clr_bound hη hb
  by_contra! hs
  have hh := shell_small he hu hs.le hB
  apply ha
  rcases hu with rfl|rfl
  · exact mem_comp.mp (hh ▸ mem_comp.mpr hc)
  exact (mem_comp.mp (hh ▸ mem_comp.mpr hc.symm)).symm

theorem factor_change (hη : 0 ≤ η) (hb : M.AtLeast η) (he : e ∈ shell v r)
    (hB : Disjoint B (shell v r)) (A : Finset G.E) :
    M.factor e (B ∪ A) ≤ M.factor e A + 2*M.tail η v r e := by
  have ht := M.tail_pos η v r e
  by_cases ha : G.conn A (G.left e) (G.right e)
  · exact (M.fac_bound _ _).2.trans (by simp [factor,ratio,ha,ht.le])
  have hh : M.factor e A = same M.c (M.clr (G.left e) A) (M.clr (G.right e) A) :=
    ite_eq_right ha
  rw [hh]
  by_cases hc : G.conn (B ∪ A) (G.left e) (G.right e)
  · have hl := M.clr_both hη hb he (Or.inl rfl) hB ha hc
    have hr := M.clr_both hη hb he (Or.inr rfl) hB ha hc
    have h1 := sub_nonneg.mpr (M.clr_allowed (G.left e) A).2
    have h2 := sub_nonneg.mpr (M.clr_allowed (G.right e) A).2
    have hs := mul_nonneg h1 h2
    refine (M.fac_bound _ _).2.trans ?_
    unfold same
    linarith only [hl,hr,hs,div_nonneg hs M.hc.le]
  rw [show M.factor e (B ∪ A) = same M.c (M.clr (G.left e) (B ∪ A))
        (M.clr (G.right e) (B ∪ A)) from ite_eq_right hc]
  have step (i j : G.V) (hi : G.touch e i) (D : Finset G.E) :
      same M.c (M.clr i (B ∪ A)) (M.clr j D) - same M.c (M.clr i A) (M.clr j D)
        ≤ M.tail η v r e := by
    rw [same_diff]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr (M.clr_mono _ subset_union_right))
      ((slope_le M.hc ((M.clr_allowed _ _).unit M.hc)).trans (M.clr_allowed _ _).2)).trans
      (sub_le_iff_le_add'.mpr (M.clr_change hη hb he hi hB A))
  have h1 := step _ (G.right e) (Or.inl rfl) (B ∪ A)
  have h2 := step _ (G.left e) (Or.inr rfl) A
  rw [same_symm,same_symm M.c (M.clr (G.right e) A)] at h2
  linarith only [h1,h2]

end
end Bethe.Model
