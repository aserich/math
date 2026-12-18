module
public import Bethe.RowMove
public import Bethe.LogMajor

@[expose] public section
namespace Bethe.Cube
noncomputable section
open Real Finset
open scoped Classical

variable {I : Type} [Fintype I] {m n : ℕ} {i j : Fin m}
    {X Y : Fin m → I → Bool} {F : (I → Bool) → ℝ}

theorem sorted_product (hF : 0 ≤ F) (hl : LSM F) (X : Fin m → I → Bool) :
    (∏ i, F (X i)) ≤ ∏ i, F (sortRows X i) := by
  let S := univ.filter (fun Y => aligned X Y ∧ (∏ i, F (X i)) ≤ ∏ i, F (Y i))
  have hs : X ∈ S := mem_filter.mpr ⟨mem_univ _,fun _ => rfl,le_rfl⟩
  obtain ⟨Y,hy,hg⟩ := exists_min_image S grade ⟨X,hs⟩
  obtain ⟨he,hp⟩ := (mem_filter.mp hy).2
  have ha : Antitone Y := by
    intro i j hij
    rcases hij.eq_or_lt with rfl|hlt
    · exact le_rfl
    by_contra hb
    exact (grade_decreases hlt hb).not_ge (hg _ (mem_filter.mpr
      ⟨mem_univ _,fun a => (he a).trans (pair_aligned Y hlt.ne a),
       hp.trans (product_increases hF hl Y hlt.ne)⟩))
  have hh : sortRows X = Y := by
    funext i a
    have hu : Antitone (columns Y a) := fun _ _ h => ha h a
    change down (columns X a) i = columns Y a i
    exact (show down (columns X a) i = down (columns Y a) i by
      simp only [down,he a]).trans (congrFun (sorted hu) i)
  rwa [hh]

theorem double_sort (X : Fin n → Fin m → Bool) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, down (sortRows X i) = sortRows X i ∘ σ := by
  let e a := OrderDual.toDual (count (columns X a))
  let σ := Tuple.sort e
  refine ⟨σ,fun i => ?_⟩
  have hs : Antitone (sortRows X i ∘ σ) := by
    intro a b hab
    have h : count (columns X (σ b)) ≤ count (columns X (σ a)) := Tuple.monotone_sort e hab
    change decide (i.val < count (columns X (σ b))) ≤ decide (i.val < count (columns X (σ a)))
    by_cases ht : i.val < count (columns X (σ b))
    · rw [decide_eq_true ht,decide_eq_true (ht.trans_le h)]
    rw [decide_eq_false ht]
    exact bot_le
  rw [← sorted hs]
  exact funext fun j => by simp [down,column_perm]

def splitWeight (f : Fin m → Bool → ℝ) (x : Fin m → Bool) := ∏ j, f j (x j)

variable {G : (Fin m → Bool) → ℝ} {f : Fin m → Bool → ℝ}

theorem one_column_prod (hG : 0 ≤ G) (hl : LSM G)
    (hb : ∀ x, G x ≤ splitWeight f (down x)) (X : Fin n → Fin m → Bool) :
    ∃ σ : Equiv.Perm (Fin m), (∏ i, G (X i)) ≤ ∏ i, splitWeight f (X i ∘ σ) := by
  obtain ⟨σ,hs⟩ := double_sort X
  refine ⟨σ,(sorted_product hG hl X).trans ?_⟩
  have he := prod_le_prod₀ (s:=univ) (fun i _ => hG (sortRows X i))
    (fun i _ => hb (sortRows X i))
  refine he.trans_eq ?_
  simp_rw [hs,splitWeight,Function.comp_apply]
  rw [prod_comm,prod_comm (s:=univ) (t:=univ) (f:=fun i j => f j (X i (σ j)))]
  exact prod_congr rfl fun j _ => column_prod (f j) (sorted_count (columns X (σ j)))

theorem one_column (hG : 0 ≤ G) (hl : LSM G) (hf : ∀ i, 0 ≤ f i)
    (hb : ∀ x, G x ≤ splitWeight f (down x)) :
    (∑ x, G x) ≤ ∏ i, ∑ b, f i b := by
  rw [Fintype.prod_sum (κ:=fun _ => Bool) f]
  refine Major.sum (H:=splitWeight f) ?_ hG (fun x => prod_nonneg fun j _ => hf j (x j))
  intro s
  let e := (Fintype.equivFin s).symm
  let X k := (e k).val
  obtain ⟨σ,hσ⟩ := one_column_prod hG hl hb X
  let p := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  refine ⟨p,?_⟩
  rw [← prod_attach,← prod_attach s (fun i => splitWeight f (p i)),
    show s.attach = (univ : Finset ↥s) from rfl,
    ← Equiv.prod_comp e (fun x => G x.val),
    ← Equiv.prod_comp e (fun x => splitWeight f (p x.val))]
  exact hσ

end
end Bethe.Cube
