module
public import Bethe.MergeCost

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}


variable {S : Finset G.V}

theorem part_deletions (F D : Finset G.E) (hn : Disjoint D F) (hs : EndsIn (G:=G) (D ∪ H) S) :
    M.part F ∅ * (∏ e ∈ D, (1+M.w e)) ≤ M.part (D ∪ F) H * exp (S.card * log (1+M.c)) := by
  induction D using Finset.induction_on generalizing H with
  | empty =>
    rw [empty_union] at hs
    rw [Finset.prod_empty,mul_one,empty_union]
    rw [part_free,Zsub,part,Finset.sum_mul]
    refine sum_le_sum fun A _ => ?_
    rw [weight,raw,mul_assoc]
    exact mul_le_mul_of_nonneg_left (clusters_bound M.hc M.hb hs A) (prod_nonneg fun e _ => M.hw e)
  | @insert e D he ih =>
    obtain ⟨he',hn'⟩ := disjoint_insert_left.mp hn
    have h1 := ih (H:=H) hn' (hs.smaller (union_subset_union (subset_insert _ _) (Subset.refl _)))
    have h2 := ih (H:=insert e H) hn' (by rwa [union_insert,← insert_union])
    rw [insert_union,M.part_insert H (by simp [he,he']),Finset.prod_insert he,
      mul_left_comm (M.part _ _),add_mul (1:ℝ),one_mul,add_mul,mul_assoc (M.w e)]
    exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (M.hw e))

theorem delete_pressure (F : Finset G.E) (hs : EndsIn (G:=G) (univ \ F) S) :
    M.pressure ≤ subP M.c M.b M.w F ∧
    subP M.c M.b M.w F ≤ M.pressure + (S.card:ℝ)/G.n * log (1+M.c) := by
  refine ⟨(subP_all _ _ _).symm.trans_le (subP_anti M.hc M.hb M.hw (subset_univ _)),?_⟩
  have h := M.part_deletions F (univ \ F) (H:=∅) sdiff_disjoint (by rwa [union_empty])
  rw [sdiff_union_of_subset (subset_univ _),part_full,part_free] at h
  have hp (e : G.E) : 0 < 1+M.w e := add_pos_of_pos_of_nonneg one_pos (M.hw e)
  have h1 := Zsub_pos M.hc M.b M.hw F
  have h2 : 0 < G.Z M.c M.b M.w := M.part_full ▸ M.part_pos univ ∅
  have h3 := prod_pos (s:=univ \ F) fun e _ => hp e
  have hl := log_le_log (mul_pos h1 h3) h
  rw [log_mul h1.ne' h3.ne',log_mul h2.ne' (exp_pos _).ne',
      Real.log_prod (fun e _ => (hp e).ne'),log_exp] at hl
  rw [subP,pressure,P,div_mul_eq_mul_div,← add_div,div_le_div_iff_of_pos_right G.n_pos]
  have hh := sum_sdiff (f:=fun e => log (1+M.w e)) (subset_univ F)
  linarith only [hl,hh]

end
end Bethe.Model
