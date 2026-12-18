module
public import UE.Backbone
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}


variable {V : Type} [Fintype V] [DecidableEq V]

def occurrences (x : Table V m k) (e : Fin m) : Finset V := univ.image (x e)

def internalRows (x : Table V m k) (S : Finset V) :=
  univ.filter (fun e => ∀ j, x e j ∈ S)

omit [Fintype V] in
theorem internal_size (x : Table V m k) (S : Finset V) :
    (internalRows x S).card = ∑ e, inside (x e) S := by
  rw [internalRows,card_filter]
  simp [inside]

omit [Fintype V] in
theorem internal_iff (x : Table V m k) (S : Finset V) (e : Fin m) :
    e ∈ internalRows x S ↔ occurrences x e ⊆ S := by
  simp [internalRows,occurrences,image_subset_iff]

/-- Orient every assigned row toward an incident vertex, at most once per
vertex. Up to l unassigned rows may use distinct auxiliary destinations. -/
def assignable (x : Table V m k) (l : ℕ) :=
  ∃ f : Fin m → V ⊕ Fin l, Function.Injective f ∧
    ∀ e, f e ∈ (occurrences x e).disjSum univ

theorem assignment_iff (x : Table V m k) (l : ℕ) :
    assignable x l ↔ hall 1 x ≤ l := by
  rw [assignable,← all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · intro h
    apply peak_le
    intro S
    have hu : (internalRows x S).biUnion (fun e =>
          (occurrences x e).disjSum (univ : Finset (Fin l))) ⊆ S.disjSum univ := by
      intro i hi
      obtain ⟨e,he,ht⟩ := mem_biUnion.mp hi
      cases i with
      | inl v => exact inl_mem_disjSum.mpr ((internal_iff ..).mp he (inl_mem_disjSum.mp ht))
      | inr _ => exact inr_mem_disjSum.mpr (mem_univ _)
    have hc := (h _).trans (card_le_card hu)
    rw [card_disjSum,card_univ,Fintype.card_fin] at hc
    rw [grant_apply,debit,← internal_size]
    linarith only [show ((internalRows x S).card:ℝ) ≤ S.card + (l:ℝ) by exact_mod_cast hc]
  intro h I
  by_cases hh : I.Nonempty
  · obtain ⟨e,he⟩ := hh
    let S := I.biUnion (occurrences x)
    have hu : I ⊆ internalRows x S :=
      fun i hi => (internal_iff ..).mpr (fun v hv => mem_biUnion.mpr ⟨i,hi,hv⟩)
    have ht : S.disjSum (univ : Finset (Fin l)) ⊆
        I.biUnion (fun j => (occurrences x j).disjSum univ) := by
      rintro (v|i) hi
      · obtain ⟨j,hj,hv⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hi)
        exact mem_biUnion.mpr ⟨j,hj,inl_mem_disjSum.mpr hv⟩
      exact mem_biUnion.mpr ⟨e,he,inr_mem_disjSum.mpr (mem_univ _)⟩
    refine (card_le_card hu).trans (le_trans ?_ (card_le_card ht))
    rw [card_disjSum,card_univ,Fintype.card_fin]
    have hv := (to_peak (grant (debit V 1) inside x) S).trans h
    rw [grant_apply,debit,← internal_size] at hv
    exact_mod_cast (show ((internalRows x S).card:ℝ) ≤ S.card + (l:ℝ) by linarith)
  simp [not_nonempty_iff_eq_empty.mp hh]

theorem deficiency (x : Table V m k) :
    ∃ r : ℕ, hall 1 x = r ∧ IsLeast {i | assignable x i} r := by
  let S := backbone x
  have he : hall 1 x = -1*(S.card:ℝ)+(internalRows x S).card := by
    change balance x 1 S = _
    rw [balance_apply,internal_size]
  have hl : (S.card:ℝ) ≤ (internalRows x S).card := by linarith only [he,hall_nn x 1]
  let r := (internalRows x S).card - S.card
  have hh : hall 1 x = r := by
    rw [he,show (r:ℝ) = _ from Nat.cast_sub (by exact_mod_cast hl : S.card ≤ _)]
    ring
  refine ⟨r,hh,(assignment_iff x _).mpr hh.le,fun l h => ?_⟩
  exact_mod_cast hh.symm.le.trans ((assignment_iff x _).mp h)

theorem fully_orientable (x : Table V m k) :
    hall 1 x = 0 ↔ ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, ∃ j, x i j = f i := by
  have hi (I : Finset (Fin m)) : I.biUnion (fun e =>
      (occurrences x e).disjSum (univ : Finset (Fin 0))) =
      (I.biUnion (occurrences x)).disjSum univ := by
    ext y
    cases y with
    | inl v => simp
    | inr i => exact Fin.elim0 i
  have hd : hall 1 x = 0 ↔ assignable x 0 := by
    rw [assignment_iff,Nat.cast_zero]; exact ⟨fun h => h.le,fun h => h.antisymm (hall_nn _ _)⟩
  rw [hd,assignable,← all_card_le_biUnion_card_iff_existsInjective']
  simp only [hi,card_disjSum,card_univ,Fintype.card_fin,add_zero]
  rw [all_card_le_biUnion_card_iff_existsInjective']
  simp [occurrences]

end
end UE
