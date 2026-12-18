module
public import Cycles.Graph

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset Real
open scoped Classical

variable {G : Graph} {A : Finset G.E} {e : G.E} {v u : G.V}

theorem conn_insert_iff :
    G.conn (insert e A) v u ↔
    G.conn A v u ∨ (G.conn A v (G.left e) ∨ G.conn A v (G.right e)) ∧
      (G.conn A (G.left e) u ∨ G.conn A (G.right e) u) := by
  have up (x y : G.V) (h : G.conn A x y) := h.mono (subset_insert e A)
  constructor
  · intro h
    apply (h.closed (S := fun w => G.conn A v w ∨
        (G.conn A v (G.left e) ∨ G.conn A v (G.right e)) ∧
          (G.conn A (G.left e) w ∨ G.conn A (G.right e) w)) ?_).mp (Or.inl (.refl v))
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · have ha := conn.refl (A := A) (G.left f)
      have hb := conn.refl (A := A) (G.right f)
      tauto
    · have h1 := conn.edge hf
      have eq (w : G.V) : G.conn A w (G.left f) ↔ G.conn A w (G.right f) :=
        ⟨fun a => a.trans h1, fun a => a.trans h1.symm⟩
      simp only [eq]
  · have he := conn.edge (mem_insert_self e A)
    rintro (h|⟨h|h,p|p⟩)
    · exact up _ _ h
    · exact up _ _ (h.trans p)
    · exact (up _ _ h).trans (he.trans (up _ _ p))
    · exact (up _ _ h).trans (he.symm.trans (up _ _ p))
    · exact up _ _ (h.trans p)

theorem comp_insert_of_outside
    (h : v ∉ G.comp A (G.left e) ∪ G.comp A (G.right e)) :
    G.comp (insert e A) v = G.comp A v := by
  ext u
  simp only [mem_union, mem_comp] at h
  simp only [mem_comp, conn_insert_iff]
  exact ⟨fun p => p.elim id fun q => (h (q.1.imp conn.symm conn.symm)).elim, Or.inl⟩

theorem comp_insert_of_inside
    (h : v ∈ G.comp A (G.left e) ∪ G.comp A (G.right e)) :
    G.comp (insert e A) v = G.comp A (G.left e) ∪ G.comp A (G.right e) := by
  simp only [mem_union, mem_comp] at h
  ext u
  simp only [mem_union, mem_comp, conn_insert_iff]
  exact ⟨fun p => p.elim (fun q => h.imp (fun a => a.trans q) (fun a => a.trans q))
    (fun q => q.2), fun p => Or.inr ⟨h.imp conn.symm conn.symm,p⟩⟩

theorem comp_insert_of_conn (h : G.conn A (G.left e) (G.right e)) (v : G.V) :
    G.comp (insert e A) v = G.comp A v := by
  by_cases hv : v ∈ G.comp A (G.left e) ∪ G.comp A (G.right e)
  · rw [comp_insert_of_inside hv, h.comp_eq, union_idempotent]
    rw [h.comp_eq, union_idempotent] at hv
    exact (mem_comp.mp hv).comp_eq
  exact comp_insert_of_outside hv

theorem comp_disjoint (h : ¬ G.conn A v u) :
    Disjoint (G.comp A v) (G.comp A u) := by
  apply Finset.disjoint_left.mpr
  intro x h1 h2
  exact h ((mem_comp.mp h1).trans (mem_comp.mp h2).symm)

def mass (G : Graph) (f : ℕ → ℝ) (A : Finset G.E) :=
  ∑ S ∈ G.comps A, f S.card

theorem mass_root (f : ℕ → ℝ) (A : Finset G.E) :
    G.mass f A = ∑ v, f (G.comp A v).card / (G.comp A v).card :=
  sum_components A (fun S => f S.card)

theorem mass_insert (f : ℕ → ℝ) (A : Finset G.E) (e : G.E) :
    G.mass f (insert e A) - G.mass f A =
      if G.conn A (G.left e) (G.right e) then 0 else
        f ((G.comp A (G.left e)).card + (G.comp A (G.right e)).card) -
        f (G.comp A (G.left e)).card - f (G.comp A (G.right e)).card := by
  rw [mass_root, mass_root]
  split
  next h => simp only [comp_insert_of_conn h, sub_self]
  next h =>
    let L := G.comp A (G.left e)
    let R := G.comp A (G.right e)
    let U := L ∪ R
    have hd := comp_disjoint h
    have reduce (A' : Finset G.E) (u : G.V) :
        (∑ v ∈ G.comp A' u, f (G.comp A' v).card / (G.comp A' v).card) =
          f (G.comp A' u).card := by
      have hp : 0 < ((G.comp A' u).card : ℝ) := by exact_mod_cast comp_pos A' u
      calc
        _ = ∑ _ ∈ G.comp A' u, f (G.comp A' u).card / (G.comp A' u).card :=
          sum_congr rfl fun v hv => by rw [(mem_comp.mp hv).comp_eq.symm]
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
    have hi : G.comp (insert e A) (G.left e) = U :=
      comp_insert_of_inside (mem_union_left _ (mem_comp.mpr (conn.refl _)))
    rw [← sum_sub_distrib, ← sum_subset (subset_univ U) (fun v _ hv => by
      rw [comp_insert_of_outside hv, sub_self]), sum_sub_distrib]
    have hi' := reduce (insert e A) (G.left e)
    rw [hi] at hi'
    rw [hi', sum_union hd, reduce, reduce,
        card_union_of_disjoint hd]
    ring
theorem k_insert (A : Finset G.E) (e : G.E) :
    (G.k (insert e A) : ℝ) - G.k A =
      if G.conn A (G.left e) (G.right e) then 0 else -1 := by
  simpa [mass, k] using (mass_insert (fun _ => 1) A e)

theorem k_bounds (A : Finset G.E) : (G.k A : ℝ) ∈ Set.Icc 0 G.n := by
  refine ⟨by positivity, ?_⟩
  exact_mod_cast (show G.k A ≤ Fintype.card G.V by
    unfold k comps; exact card_image_le.trans_eq card_univ)

def cut (K a : ℕ) : ℝ := max (1 - (a : ℝ)/K) 0
def softK (G : Graph) (K : ℕ) := G.mass (cut K)

theorem cut_nn (K a : ℕ) : 0 ≤ cut K a := le_max_right _ _
theorem cut_le (K a : ℕ) : cut K a ≤ 1 :=
  max_le (sub_le_self _ (by positivity)) zero_le_one
theorem cut_drop {a b : ℕ} (K : ℕ) (hab : a ≤ b) : cut K b ≤ cut K a :=
  max_le_max (sub_le_sub_left
    (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)) _) le_rfl

theorem softK_gap (K : ℕ) (A : Finset G.E) :
    (G.k A : ℝ) - G.softK K A ∈ Set.Icc 0 (G.n / K) := by
  unfold softK
  rw [k_root, mass_root, ← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun v _ => sub_nonneg.mpr ?_
    exact div_le_div_of_nonneg_right (cut_le _ _) (by positivity)
  · calc
      _ ≤ ∑ _v : G.V, (1 : ℝ) / K := by
        refine sum_le_sum fun v _ => ?_
        have hp : 0 < ((G.comp A v).card : ℝ) := by exact_mod_cast comp_pos A v
        rw [← sub_div, div_le_iff₀ hp]
        have h : 1 - ((G.comp A v).card : ℝ)/K ≤ cut K (G.comp A v).card :=
          le_max_left _ _
        rw [div_mul_eq_mul_div, one_mul]
        linarith
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem cut_diff (K a b : ℕ) :
    cut K (a+b) - cut K a - cut K b = -min 1 (cut K a + cut K b) := by
  simp only [cut, Nat.cast_add, add_div]
  have ha : (0:ℝ) ≤ (a:ℝ)/K := by positivity
  have hb : (0:ℝ) ≤ (b:ℝ)/K := by positivity
  rcases le_total 1 ((a:ℝ)/K + (b:ℝ)/K) with h|h
  · rw [max_eq_right (by linarith : 1 - ((a:ℝ)/K + (b:ℝ)/K) ≤ 0)]
    rw [min_eq_right (by
      rcases le_total 1 ((a:ℝ)/K) with h1|h1 <;>
        rcases le_total 1 ((b:ℝ)/K) with h2|h2 <;>
        first | rw [max_eq_left (by linarith : 0 ≤ 1 - (a:ℝ)/K)]
              | rw [max_eq_right (by linarith : 1 - (a:ℝ)/K ≤ 0)]
      all_goals first | rw [max_eq_left (by linarith : 0 ≤ 1 - (b:ℝ)/K)]
                      | rw [max_eq_right (by linarith : 1 - (b:ℝ)/K ≤ 0)]
      all_goals linarith)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ 1 - ((a:ℝ)/K + (b:ℝ)/K)),
        max_eq_left (by linarith : 0 ≤ 1 - (a:ℝ)/K),
        max_eq_left (by linarith : 0 ≤ 1 - (b:ℝ)/K), min_eq_left (by linarith)]
    ring

theorem softK_diff (K : ℕ) (A : Finset G.E) (e : G.E) :
    G.softK K (insert e A) - G.softK K A =
      if G.conn A (G.left e) (G.right e) then 0 else
        -min 1 (cut K (G.comp A (G.left e)).card + cut K (G.comp A (G.right e)).card) := by
  rw [softK, mass_insert, cut_diff]

theorem softK_diff_bounds (K : ℕ) (A : Finset G.E) (e : G.E) :
    G.softK K (insert e A) - G.softK K A ∈ Set.Icc (-1) 0 := by
  rw [softK_diff]
  split
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨neg_le_neg (min_le_left _ _), neg_nonpos.mpr
        (le_min zero_le_one (add_nonneg (cut_nn _ _) (cut_nn _ _)))⟩

theorem softK_inc (K : ℕ) {A B : Finset G.E} (h : A ⊆ B) (e : G.E) :
    G.softK K (insert e A) - G.softK K A ≤ G.softK K (insert e B) - G.softK K B := by
  by_cases hb : G.conn B (G.left e) (G.right e)
  · exact (softK_diff_bounds K A e).2.trans_eq (by rw [softK_diff, ite_eq_left hb])
  have ha : ¬G.conn A (G.left e) (G.right e) := fun p => hb (p.mono h)
  rw [softK_diff, softK_diff, ite_eq_right ha, ite_eq_right hb]
  exact neg_le_neg (min_le_min le_rfl (add_le_add
      (cut_drop K (card_le_card (comp_mono _ h))) (cut_drop K (card_le_card (comp_mono _ h)))))

end
end Cycles.Graph
