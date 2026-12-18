module
public import Bethe.Refinement

@[expose] public section
namespace Bethe.Tree.Ball
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {v : T.V} {u : S.V} {a b : Option ℕ}
  {R R' : ℝ → ℝ → Prop} {P : Paint} {r k : ℕ} {W δ ε : ℝ}

def thresholds (A : Finset ℝ) : Paint where
  mark x := number (univ.filter fun t : ↥A => x < t.val)
  meas := meas_discrete number (meas_filter measurable_const
    (fun t => measurableSet_lt measurable_id measurable_const))
  small := (Set.finite_range (number (A:=Finset ↥A))).subset (by
    rintro _ ⟨x,rfl⟩;exact ⟨_,rfl⟩)

theorem same_thresholds (A : Finset ℝ) (x y : ℝ) :
    colored (thresholds A) x y ↔ ∀ t ∈ A, x < t ↔ y < t := by
  simp only [colored,thresholds,number_inj.eq_iff,Finset.ext_iff,mem_filter,mem_univ,true_and]
  exact ⟨fun h t ht => h ⟨t,ht⟩,fun h t => h _ t.property⟩

def atoms (T : Tree) (f : T.V → ℝ) := {x | 0 < T.μ {v | f v = x}}

theorem count_atoms (T : Tree) {f : T.V → ℝ} (hf : Measurable f) :
    (atoms T f).Countable := by
  refine Measure.countable_meas_pos_of_disjoint_iUnion
    (As:=fun x => {v | f v = x}) (fun x => measurableSet_eq_fun hf measurable_const) ?_
  exact fun _ _ h => Set.disjoint_left.mpr fun _ h₁ h₂ =>
    h ((show _ = _ from Eq.symm h₁).trans h₂)

def singular (T : Tree) := atoms T T.b ∪ ⋃ i, atoms T (fun v => T.w v i)

theorem count_singular (T : Tree) : (singular T).Countable :=
  (count_atoms _ T.mb).union (Set.countable_iUnion fun i => count_atoms _ (T.mw i))

theorem between (T : Tree) {x y : ℝ} (h : x < y) : ∃ t ∉ singular T, x < t ∧ t < y := by
  by_contra! h'
  have hs : Set.Ioo x y ⊆ singular T := by
    intro t ht
    exact by_contradiction fun e => not_le.mpr ht.2 (h' t e ht.1)
  have he := ((count_singular T).mono hs).measure_zero volume
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at he
  exact not_lt.mpr he (sub_pos.mpr h)

/-- One arbitrarily fine palette works for every radius, even with atoms
in either mark distribution. -/
theorem cuts_exist (T : Tree) (W : ℝ) (hδ : 0 < δ) :
    ∃ A : Finset ℝ, (∀ t ∈ A, t ∉ singular T) ∧ (thresholds A).Fine W δ := by
  let D := Set.Icc (0:ℝ) W
  let K := (D ×ˢ D) ∩ {z | δ ≤ |z.1-z.2|}
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
  let U := fun t : ↥(singular T)ᶜ =>
    {z : ℝ × ℝ | (z.1 < t.val ∧ t.val < z.2) ∨ (z.2 < t.val ∧ t.val < z.1)}
  have ho : ∀ t, IsOpen (U t) := fun _ =>
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)).union
        ((isOpen_lt continuous_snd continuous_const).inter
          (isOpen_lt continuous_const continuous_fst))
  have hs : K ⊆ ⋃ t, U t := by
    rintro ⟨x,y⟩ ⟨_,h⟩
    change δ ≤ |x-y| at h
    rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp (hδ.trans_le h))) with h'|h'
    · obtain ⟨t,ht,he⟩ := between T h'
      exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,.inl he⟩
    obtain ⟨t,ht,he⟩ := between T h'
    exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,.inr he⟩
  obtain ⟨B,hB⟩ := hk.elim_finite_subcover U ho hs
  refine ⟨B.image Subtype.val,?_,?_⟩
  · intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact a.property
  intro x hx y hy he
  by_contra! h
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (hB (show (x,y) ∈ K from ⟨⟨hx,hy⟩,h⟩))
  obtain ⟨ht,e⟩ := Set.mem_iUnion.mp ht
  have hh := (same_thresholds _ _ _).mp he t.val (mem_image_of_mem _ ht)
  exact e.elim (fun a => (hh.mp a.1).asymm a.2) (fun a => (hh.mpr a.1).asymm a.2)

end
end Bethe.Tree.Ball
