module
public import Bethe.Influence

@[expose] public section
namespace Bethe.Tree.Mask
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n r i j R s : ℕ} {v : T.V}
    {Z : T.Mask} {f : T.V → ℕ → ℝ} {g : T.V → ℝ}

variable (Z)

/-- A distinguished edge is seen within r steps along the specified
arm, with the first edge counted as step one. -/
def near : ℕ → T.V → ℕ → Prop
  | 0 => fun _ _ => False
  | n+1 => fun v i => Z.use v i ∨
      ∃ j ∈ (T.ports (T.move v i)).erase (T.back v i), near n (T.move v i) j

theorem near_m (n i : ℕ) : MeasurableSet {v | Z.near n v i} := by
  induction n generalizing i with
  | zero => exact MeasurableSet.empty
  | succ n ih =>
    have he : {v | Z.near (n+1) v i} = {v | Z.use v i} ∪ ⋃ j,
        {v | j ∈ (T.ports (T.move v i)).erase (T.back v i)} ∩
        {v | Z.near n (T.move v i) j} := by
      ext; simp only [near,Set.mem_ofPred,Set.mem_union,Set.mem_iUnion,Set.mem_inter_iff]
    rw [he]
    have hm : Measurable (fun v => (T.ports (T.move v i)).erase (T.back v i)) :=
      meas_discrete (fun a : Finset ℕ × ℕ => a.1.erase a.2) ((T.mp.comp (T.mm i)).prodMk (T.mr i))
    exact (Z.test i).union (MeasurableSet.iUnion fun j =>
      ((measurableSet_mem_finset j).preimage hm).inter ((T.mm i) (ih j)))

theorem near_mono (v : T.V) (i : ℕ) : Monotone (fun n => Z.near n v i) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing v i with
  | zero => exact False.elim
  | succ n ih =>
    rintro (he|⟨j,hj,h⟩)
    · exact .inl he
    exact .inr ⟨j,hj,ih _ _ h⟩

def clear (r : ℕ) (v : T.V) (i : ℕ) := ∀ j ∈ (T.ports v).erase i, ¬Z.near r v j

/-- At step r the first marked edge is exactly r+1 edges away,
with every other direction free through 2R+1-r steps. -/
def wave (R r : ℕ) (v : T.V) (i : ℕ) :=
  Z.near (r+1) v i ∧ ¬Z.near r v i ∧ Z.clear (2*R+1-r) v i

theorem clear_m (r i : ℕ) : MeasurableSet {v | Z.clear r v i} :=
  ms_all fun j => ((measurableSet_mem_finset j).preimage (T.merase i)).imp (Z.near_m r j).compl

theorem wave_m (R r i : ℕ) : MeasurableSet {v | Z.wave R r v i} :=
  (Z.near_m (r+1) i).inter ((Z.near_m r i).compl.inter (Z.clear_m _ i))

theorem wave_zero (R : ℕ) (v : T.V) (i : ℕ) :
    Z.wave R 0 v i ↔ Z.use v i ∧ Z.clear (2*R+1) v i := by
  simp [wave,near]

variable {Z}
theorem unique (hr : r ≤ R) (hs : s ≤ R) (hi : i ∈ T.ports v)
    (h : Z.wave R r v i) (h' : Z.wave R s v j) : r = s ∧ i = j := by
  have he : i = j := by
    by_contra hn
    exact h'.2.2 i (mem_erase.mpr ⟨hn,hi⟩)
      (Z.near_mono v i (show r+1 ≤ 2*R+1-s by omega) h.1)
  subst j
  refine ⟨?_,rfl⟩
  rcases lt_trichotomy r s with hl|he|hg
  · exact (h'.2.1 (Z.near_mono v i hl h.1)).elim
  · exact he
  exact (h.2.1 (Z.near_mono v i hg h'.1)).elim

theorem other_free (hr : r ≤ R) (h : Z.wave R r v i)
    (hj : j ∈ (T.ports v).erase i) : ¬Z.use v j := by
  intro he
  exact h.2.2 j hj (Z.near_mono v j (show 1 ≤ 2*R+1-r by omega) (.inl he))

theorem forward (hr : r < R) (hi : i ∈ T.ports v) (h : Z.wave R r v i)
    (hj : j ∈ (T.ports v).erase i) :
    Z.wave R (r+1) (T.move v j) (T.back v j) := by
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  refine ⟨.inr ⟨i,?_,?_⟩,?_,?_⟩
  · rw [T.reverse _ _ hj',T.twice _ _ hj']
    exact mem_erase.mpr ⟨Ne.symm hne,hi⟩
  · rw [T.reverse _ _ hj']
    exact h.1
  · simp only [near,T.reverse _ _ hj',T.twice _ _ hj']
    rintro (ha|⟨l,hl,he⟩)
    · exact other_free hr.le h hj ((Z.rev v j hj').mpr ha)
    by_cases hel : l = i
    · exact h.2.1 (hel ▸ he)
    exact h.2.2 l (mem_erase.mpr ⟨hel,(mem_erase.mp hl).2⟩)
      (Z.near_mono v l (show r ≤ 2*R+1-r by omega) he)
  intro k hk he
  have h₁ := h.2.2 j hj
  rw [show 2*R+1-r = 2*R+1-(r+1)+1 by omega,near] at h₁
  exact h₁ (.inr ⟨k,hk,he⟩)

end
end Bethe.Tree.Mask
