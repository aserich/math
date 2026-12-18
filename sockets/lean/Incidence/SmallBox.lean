module
public import Incidence.RoundedValue

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


abbrev vars (i : Edge) := (variableSet v (v i)).erase i
abbrev near (i : Edge) := (atCheck w (w i)).erase i

theorem reach : ∀ i, w i ≠ 0 → #(near i) ≤ 5 ∧ ∀ j ∈ near i, j ≠ 0 := by
  decide +kernel
theorem two : ∀ i, i ≠ 0 → v i ≠ 3 →
    ∃ j ∈ vars i, ∃ l ∈ vars i, j ≠ l ∧ w j ≠ 0 ∧ w l ≠ 0 := by
  decide +kernel
theorem one : ∀ i, v i = 3 →
    ∃ j ∈ vars i, w j ≠ 0 ∧ ∀ l ∈ near j, v l ≠ 3 := by decide +kernel
theorem covered : ∀ a : Fin 5, ∃ i : Edge, i ∈ variableSet v a ∧ 0 ∉ near i := by
  decide +kernel

variable {x : Point} {u ε : ℝ}

theorem union_bound (hx : x ∈ Cube 15) (hu : 0 ≤ u) {i} (hi : w i ≠ 0)
    (h : ∀ j ∈ near i, x j ≤ u) : response w x i ≤ 5 * u := by
  have aux (I : Finset Edge) : 1 - success I x ≤ ∑ j ∈ I, x j := by
    induction I using Finset.induction_on with
    | empty => simp [success]
    | @insert j J hj ih =>
      have he : success (insert j J) x = (1-x j) * success J x := prod_insert hj
      rw [he,sum_insert hj]
      linarith [mul_le_of_le_one_right (hx.1 j : 0 ≤ x j) (success_mem J hx).2]
  refine (aux (near i)).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (reach i hi).1) hu

theorem to_checks (he : ε ∈ Pr) (hx : x ∈ Cube 15) (h : T ε x = x) (i : Edge)
    {I : Finset Edge} (hs : I ⊆ vars i) : x i ≤ ∏ j ∈ I, response w x j := by
  have hy := response_mem w hx
  calc x i = T ε x i := (congrFun h i).symm
       _ ≤ ∏ j ∈ vars i, response w x j :=
          mul_le_of_le_one_left (prod_nonneg fun j _ => hy.1 j) ((noise_mem he).2 _)
       _ ≤ _ := prod_le_prod_of_subset_of_le_one₀ hs
           (fun j _ => hy.1 j) (fun j _ _ => hy.2 j)

theorem quadratic (he : ε ∈ Pr) (hx : x ∈ Cube 15) (h : T ε x = x)
    (hu : 0 ≤ u) (hh : ∀ i, i ≠ 0 → x i ≤ u) (i : Edge) (hi : i ≠ 0) :
    x i ≤ 125 * u^2 := by
  have hp (j) (hj : w j ≠ 0) := union_bound hx hu hj fun l hl => hh l ((reach j hj).2 l hl)
  have ht (l) (hl : l ≠ 0) (hn : v l ≠ 3) : x l ≤ 25 * u^2 := by
    obtain ⟨j,hj,b,hb,hne,h1,h2⟩ := two l hl hn
    have H := to_checks he hx h l (I := {j,b}) (insert_subset hj (singleton_subset_iff.mpr hb))
    rw [prod_pair hne] at H
    exact (H.trans (mul_le_mul (hp j h1) (hp b h2) ((response_mem w hx).1 b)
      (by positivity))).trans_eq (by ring)
  by_cases hv : v i = 3
  · obtain ⟨j,hj,hw,hn⟩ := one i hv
    have H := to_checks he hx h i (I := {j}) (by simp [hj])
    rw [prod_singleton] at H
    refine (H.trans (union_bound hx (u := 25 * u^2) (by positivity) hw ?_)).trans_eq (by ring)
    exact fun l hl => ht l ((reach j hw).2 l hl) (hn l hl)
  exact (ht i hi hv).trans (by nlinarith [sq_nonneg u])


theorem decode (he : ε ∈ Pr) (hx : x ∈ Cube 15) (h : T ε x = x)
    (hh : ∀ i, i ≠ 0 → 125 * x i < 1) : ∀ i, i ≠ 0 → x i = 0 := by
  let I := (univ : Finset Edge).erase 0
  have hn : I.Nonempty := ⟨1,by decide⟩
  obtain ⟨i,hi,hu⟩ := exists_max_image I x hn
  have hnz := (mem_erase.mp hi).1
  have hl (j) (hj : j ≠ 0) := hu j (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have hc := quadratic he hx h (hx.1 i) hl i hnz
  have hz : x i ≤ 0 := by
    by_contra! hpos
    nlinarith [mul_lt_mul_of_pos_right (hh i hnz) hpos]
  exact fun j hj => le_antisymm ((hl j hj).trans hz) (hx.1 j)

theorem decoded {x : Point} (h : ∀ i, i ≠ 0 → x i = 0) (ε : ℝ) : G ε x = 0 := by
  have hs (I : Finset Edge) (hi : 0 ∉ I) : success I x = 1 :=
    prod_eq_one fun j hj => by rw [h j (ne_of_mem_of_not_mem hj hi), sub_zero]
  have hc (I : Finset Edge) : multiple I x = 0 := by
    by_cases hz : 0 ∈ I
    · have h0 := notMem_erase (0:Edge) I
      have ha : multiple (I.erase 0) x = 0 := by
        rw [multiple,hs _ h0,sum_eq_zero (fun j hj => by rw [h j (mem_erase.mp hj).1,zero_mul])]
        norm_num
      have hb := multiple_insert (x:=x) h0
      rwa [insert_erase hz,ha,hs _ h0,sub_self,mul_zero,mul_zero,add_zero] at hb
    rw [multiple, hs I hz,sum_eq_zero (fun j hj => by rw [h j (ne_of_mem_of_not_mem hj hz),zero_mul])]
    norm_num
  have hv (a) : site v w (noise ε) x a = 0 := by
    obtain ⟨i,hi,h0⟩ := covered a
    have hy : response w x i = 0 := by rw [response,hs _ h0,sub_self]
    rw [site,prod_eq_zero hi hy,mul_zero]
  simp [G,value,hc,hv]

end Codes.BEC.AR4JA
