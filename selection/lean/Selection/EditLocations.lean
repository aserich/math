module
public import Selection.EditTransfer

/-! Explicit signed locations for converting multigraph counts in either direction. -/
@[expose] public section
open Real Selection Finset Filter
noncomputable section
namespace Sparse.Edits
variable {I Ω S : Type} [Fintype I] [DecidableEq I]

def effect (i : I) (a : I × Bool) : ℤ :=
  if i = a.1 then (if a.2 then 1 else -1) else 0

def edits (x y : I → ℕ) := ∑ i, |(x i:ℝ)-y i|

omit [Fintype I] in
theorem script (x y : I → ℕ) (s : Finset I) :
    ∃ l : List (I × Bool), (l.length:ℝ) = ∑ i ∈ s, |(x i:ℝ)-y i| ∧
      ∀ i, (l.map (effect i)).sum = if i ∈ s then (y i:ℤ)-x i else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,fun _ => by simp⟩
  | @insert j s hj ih =>
    obtain ⟨l,hl,he⟩ := ih
    let m := (y j - x j) + (x j - y j)
    let e := (j,decide (x j ≤ y j))
    refine ⟨List.replicate m e ++ l,?_,?_⟩
    · simp only [List.length_append,List.length_replicate,Nat.cast_add,hl,sum_insert hj]
      congr 1
      unfold m
      rcases le_total (x j) (y j) with h|h
      · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
          abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
        ring
      rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    · intro i
      by_cases hi : i = j
      · subst i
        simp only [List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,he,
          hj,ite_false,add_zero,Finset.mem_insert_self,ite_true,e,effect]
        by_cases h : x j ≤ y j <;> simp [h,m]
        omega
      simp [effect,e,he,hi]

def applyEdits (x : I → ℕ) (l : Transcript (I × Bool)) (i : I) : ℕ :=
  (x i + ((List.ofFn l.2).map (effect i)).sum).toNat
def undoEdits (y : I → ℕ) (l : Transcript (I × Bool)) (i : I) : ℕ :=
  ((y i:ℤ) - ((List.ofFn l.2).map (effect i)).sum).toNat

theorem reversible_script (x y : I → ℕ) :
    ∃ l : Transcript (I × Bool), (l.1:ℝ) = edits x y ∧
      applyEdits x l = y ∧ undoEdits y l = x := by
  obtain ⟨l,hl,he⟩ := script x y univ
  refine ⟨⟨l.length,l.get⟩,hl,?_,?_⟩
  · funext i
    simp [applyEdits,he]
  · funext i
    simp [undoEdits,he]

theorem signed_comparison [Nonempty I] [Fintype S] {p : Ω → ℝ} {σ : Ω → S}
    {x y : Ω → I → ℕ} (hn : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (Q : Observation p σ x) (R : Observation p σ y)
    {M : ℝ} (hm : HasSum (fun i => p i * edits (x i) (y i)) M) :
    |Q.conditional - R.conditional| ≤ log 2 + M * log (4 * Fintype.card I) := by
  choose e he ha hb using fun i => reversible_script (x i) (y i)
  have he' : HasSum (fun i => p i * (e i).1) M := by simp_rw [he]; exact hm
  refine (reversible hn hp Q R e he' applyEdits undoEdits (fun i _ => ha i)
    (fun i _ => hb i)).trans_eq ?_
  simp only [budget,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  ring_nf

theorem double_edit {u : ℝ} (hu : 0 ≤ u) :
    2*(u-1+exp (-u)) ≤ 2*u^2 := by
  rw [exp_neg]
  have h := one_div_le_one_div_of_le (by positivity : 0 < u+1) (add_one_le_exp u)
  rw [one_div] at h
  have he : 1/(u+1) ≤ 1 - u + u^2 := (div_le_iff₀ (by positivity : 0 < u+1)).mpr
    (by nlinarith [pow_nonneg hu 3])
  linarith

theorem total_edits_bound {n : ℕ} (hn : 0 < (n:ℝ)) {b : ℝ} (hb : 0 ≤ b)
    {J : Type} [Fintype J] (hc : (Fintype.card J:ℝ) ≤ (n:ℝ)^2)
    (u : J → ℝ) (r : Fin n → ℝ) (hu : ∀ i, u i ∈ Set.Icc 0 (b/n))
    (hr : ∀ i, r i ≤ b/(2*n)) :
    (∑ j, 2*(u j-1+exp (-u j))) + (∑ i, r i) ≤ 2*b^2 + b/2 := by
  have he : ∀ j ∈ univ, 2*(u j-1+exp (-u j)) ≤ 2*(b/n)^2 := fun j _ =>
    (double_edit (hu j).1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hu j).1 (hu j).2 _) (by norm_num))
  apply (add_le_add (sum_le_sum he) (sum_le_sum (s:=univ) (fun i _ => hr i))).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  apply (add_le_add_left (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*(b/n)^2))
    ((n:ℝ)*(b/(2*n)))).trans_eq
  field_simp

open Topology in
theorem negligible (M : ℝ) :
    Tendsto (fun n : ℕ => (log 2 + M * log (4 * (n:ℝ)^2)) / n) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hc := (tendsto_const_nhds (x:=log 2 + M * log 4)).div_atTop ht
  have hl := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul (2*M)
  rw [mul_zero] at hl
  have H := hc.add hl
  rw [add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ + 2*M * (log (n:ℝ)/n) = _
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity),Real.log_pow]
  push_cast
  ring
end Sparse.Edits
