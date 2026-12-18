module
public import Bethe.ComponentCost

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Graph
variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {v u : G.V} {r R l : ℕ} {η : ℝ}


variable {δ c W : ℝ} {k d : ℕ} {S : Finset G.V} {P : Paint} {Q : Palette}


def clipBlock (δ : ℝ) (S : Finset G.V) := clipTerm M.c (∑ i ∈ S, M.b i) (δ*S.card)
def scored (δ : ℝ) (F : Finset G.E) := M.pins F + ((∑ v, M.b v) +
  ∑ S ∈ G.comps F, M.clipBlock δ S)
def bondEnergy : (G.E → Bool) → ℝ := M.scored 0 ∘ active

theorem field_nn (F : Finset G.E) (v : G.V) : 0 ≤ M.totalField F v :=
  sum_nonneg (fun _ _ => M.hb _)

theorem clipBlock_zero (S : Finset G.V) : M.clipBlock 0 S = remnant M.c (∑ i ∈ S, M.b i) := by
  rw [clipBlock,clipTerm,zero_mul,sub_zero,max_eq_left
    (remnant_bounds M.hc (sum_nonneg fun _ _ => M.hb _)).1]

theorem objective (y : G.E → Bool) :
    M.bondEnergy y = M.pins (active y) + ∑ v, (M.b v + M.piecewise M.c (active y) v) := by
  rw [bondEnergy,Function.comp_apply,scored,sum_components,sum_add_distrib]
  simp only [piecewise,totalField,clipBlock_zero,div_eq_inv_mul]

theorem bondEnergy_exp (hw : ∀ e, 0 < M.w e) (F : Finset G.E) :
    exp (M.scored 0 F) = G.weight M.c M.b M.w F := by
  have hh : ∑ v, M.b v = ∑ S ∈ G.comps F, ∑ v ∈ S, M.b v :=
    block_sum F (fun v _ => M.b v)
  rw [scored,exp_add,pins,exp_sum,weight,hh,← sum_add_distrib,exp_sum,clusters]
  congr 1
  · exact prod_congr rfl fun e _ => exp_log (hw _)
  refine prod_congr rfl fun S _ => ?_
  rw [clipBlock_zero,remnant,← log_add_exp _ M.hc,exp_log (add_pos (exp_pos _) M.hc)]

theorem bondEnergy_partition (hw : ∀ e, 0 < M.w e) :
    partition M.bondEnergy = G.Z M.c M.b M.w := by
  simp only [partition,bondEnergy,Function.comp_apply,M.bondEnergy_exp hw]
  exact Equiv.sum_comp (activeEquiv _) (G.weight M.c M.b M.w)

theorem scored_gap (hδ : 0 ≤ δ) (F : Finset G.E) :
    M.scored δ F ≤ M.scored 0 F ∧ M.scored 0 F ≤ M.scored δ F + G.n * δ := by
  constructor
  · rw [scored,scored]
    exact add_le_add le_rfl (add_le_add le_rfl (sum_le_sum fun _ _ =>
      clip_anti M.hc le_rfl (by rw [zero_mul];positivity)))
  have ht : ∑ S ∈ G.comps F, δ*S.card = G.n * δ := by
    rw [sum_components]
    have hs (v : G.V) : δ*(G.comp F v).card/(G.comp F v).card = δ :=
      mul_div_cancel_right₀ _ (by exact_mod_cast (comp_pos _ _).ne')
    simp only [hs,sum_const,card_univ,nsmul_eq_mul]
  have hh : ∑ S ∈ G.comps F, M.clipBlock 0 S ≤ (∑ S ∈ G.comps F, M.clipBlock δ S) + G.n * δ := by
    rw [← ht,← sum_add_distrib]
    apply sum_le_sum
    intro S _
    rw [clipBlock_zero]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  rw [scored,scored];linarith only [hh]

theorem scored_link (he : e ∉ F) (δ : ℝ) :
    M.scored δ (insert e F) - M.scored δ F = log (M.w e) +
    if G.conn F (G.left e) (G.right e) then 0 else
      mergeTerm M.c (M.totalField F (G.left e)) (δ*(G.comp F (G.left e)).card)
        (M.totalField F (G.right e)) (δ*(G.comp F (G.right e)).card) := by
  rw [scored,scored,pins,pins,sum_insert he]
  split
  next hh =>
    have hcomp : G.comps (insert e F) = G.comps F :=
      image_congr (fun _ _ => comp_insert_of_conn hh _)
    rw [hcomp];ring
  next hh =>
    let g := M.clipBlock δ
    have hc : ∑ S ∈ G.comps F, g S = g (G.comp F (G.left e)) +
        (g (G.comp F (G.right e)) + ∑ S ∈ rest F (G.left e) (G.right e), g S) := by
      apply exp_injective
      rw [exp_add,exp_add,exp_sum,exp_sum]
      exact prod_before hh _
    have hd : ∑ S ∈ G.comps (insert e F), g S =
        g (G.comp F (G.left e) ∪ G.comp F (G.right e)) +
        ∑ S ∈ rest F (G.left e) (G.right e), g S := by
      apply exp_injective
      rw [exp_add,exp_sum,exp_sum]
      exact prod_after _ _ _
    have hx := comp_disjoint hh
    dsimp only [g] at hc hd
    rw [hc,hd,clipBlock,card_union_of_disjoint hx,sum_union hx,Nat.cast_add,mul_add]
    unfold clipBlock totalField mergeTerm;ring
theorem scored_attractive (hδ : 0 ≤ δ) : Attractive (M.scored δ ∘ active) := by
  apply active_super
  intro s t h e he
  rw [M.scored_link (fun hx => he (h hx)),M.scored_link he]
  apply add_le_add le_rfl
  by_cases hs : G.conn s (G.left e) (G.right e)
  · simp only [hs,hs.mono h,ite_true,le_refl]
  rw [ite_eq_right hs]
  split
  · exact merge_nonpos M.hc (M.field_nn _ _) (by positivity)
  have hl (v) : M.totalField s v ≤ M.totalField t v :=
    sum_le_sum_of_subset_of_nonneg (comp_mono v h) fun _ _ _ => M.hb _
  have hn (v) : δ*(G.comp s v).card ≤ δ*(G.comp t v).card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (comp_mono v h))) hδ
  exact merge_mono M.hc (hl _) (hn _) (hl _) (hn _) (M.field_nn _ _) (by positivity)
    (M.field_nn _ _) (by positivity)

theorem scored_abs (hδ : 0 ≤ δ) (he : e ∉ F) :
    |M.scored δ (insert e F) - M.scored δ F| ≤ |log (M.w e)| + 2 * log (1+M.c) := by
  rw [M.scored_link he]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  split
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (log_nonneg (le_add_of_nonneg_right M.hc.le))
  exact merge_abs M.hc (M.field_nn _ _) (by positivity) (M.field_nn _ _) (by positivity)

theorem linked_large (hg : G.Clean k) (he : e ∉ F) (h : G.conn F (G.left e) (G.right e)) :
    k ≤ (G.comp F (G.left e)).card := by
  by_contra! hh
  have hs : G.comp F (G.left e) ⊆ G.ball (G.left e) k :=
    fun _ hj => mem_ball.mpr (comp_close (mem_comp.mp hj) (by omega))
  obtain ⟨hl,hr⟩ := forest_count (hg _) hs
  have ha := eq_of_subset_of_card_le inter_subset_left (s:=G.inner (G.comp F (G.left e)) ∩ F)
    (by omega : (G.inner (G.comp F (G.left e))).card ≤ (G.inner (G.comp F (G.left e)) ∩ F).card)
  exact he (mem_inter.mp (ha.symm ▸ (mem_inner.mpr ⟨mem_comp.mpr (.refl _),mem_comp.mpr h⟩ :
    e ∈ G.inner (G.comp F (G.left e))))).2

def mergeAt (δ : ℝ) (F : Finset G.E) (v u : G.V) :=
  mergeTerm M.c (M.totalField F v) (δ*(G.comp F v).card)
    (M.totalField F u) (δ*(G.comp F u).card)

theorem mergeAt_swap (δ : ℝ) (F : Finset G.E) (v u : G.V) :
    M.mergeAt δ F v u = M.mergeAt δ F u v := merge_symm ..

theorem scored_clean (hδ : 0 ≤ δ) (hg : G.Clean k) (hK : log (1+M.c) ≤ δ*k) (he : e ∉ F) :
    M.scored δ (insert e F) - M.scored δ F =
      log (M.w e) + M.mergeAt δ F (G.left e) (G.right e) := by
  rw [M.scored_link he,mergeAt]
  split
  next h =>
    have hh := hK.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (linked_large hg he h)) hδ)
    rw [merge_free M.hc (M.field_nn _ _) (M.field_nn _ _) hh (by positivity),
      clip_eq_zero M.hc (M.field_nn _ _) (h.comp_eq ▸ hh),neg_zero]
  rfl

end
end Bethe.Model
