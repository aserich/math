module
public import Bethe.PrefixForest

@[expose] public section
namespace Bethe.Tree.Numbering
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {T : Tree} {v : T.V} {l t s : List ℕ} {i j k : ℕ}


def step (T : Tree) (v : T.V) (l : List ℕ) (i : ℕ) :=
  if avoids i (T.itinerary v l) then l++[i] else l.dropLast

theorem forward (hv : T.visits v (l++[i])) : step T v l i = l++[i] :=
  ite_eq_left ((T.visit_last v l i).mp hv).2.2

theorem inward (T : Tree) (v : T.V) (l : List ℕ) (i : ℕ) :
    step T v (l++[i]) (T.back (T.arrival v l) i) = l := by
  simp [step,T.itinerary_append,itinerary,avoids]

theorem port_inj (T : Tree) (v : T.V) (l : List ℕ) :
    Function.Injective (step T v l) := by
  intro i j h
  have hn (k : ℕ) : l++[k] ≠ l.dropLast := by
    intro he
    have := congrArg List.length he
    simp at this
    omega
  unfold step at h
  split_ifs at h with hi hj hj
  · simpa using h
  · exact (hn _ h).elim
  · exact (hn _ h.symm).elim
  cases hh : T.itinerary v l <;> simp [hh,avoids] at hi hj
  exact hi.symm.trans hj

theorem step_laws (hl : T.visits v l) (hi : i ∈ T.ports (T.arrival v l)) :
    T.visits v (step T v l i) ∧
    T.arrival v (step T v l i) = T.move (T.arrival v l) i ∧
    step T v (step T v l i) (T.back (T.arrival v l) i) = l := by
  by_cases hh : avoids i (T.itinerary v l)
  · have hn := (T.visit_last _ _ _).mpr ⟨hl,hi,hh⟩
    rw [forward hn]
    exact ⟨hn,by rw [T.arrival_append]; rfl,inward T v l i⟩
  induction l using List.reverseRecOn with
  | nil => exact (hh trivial).elim
  | append_singleton l j _ =>
    have : T.back (T.arrival v l) j = i := by
      simpa [T.itinerary_append,itinerary,avoids] using hh
    subst i
    obtain ⟨hs,hj,_⟩ := (T.visit_last _ _ _).mp hl
    rw [inward,T.arrival_append]
    simp only [arrival,T.reverse _ _ hj,T.twice _ _ hj]
    exact ⟨hs,trivial,forward hl⟩

def row (T : Tree) (v : T.V) (l : List ℕ) :=
  if T.visits v l then (T.ports (T.arrival v l)).image (idx ∘ step T v l) else ∅

theorem visible (hl : T.visits v l) : row T v l =
    (T.ports (T.arrival v l)).image (idx ∘ step T v l) := ite_eq_left hl

theorem mem (hl : T.visits v l) (hi : i ∈ T.ports (T.arrival v l)) :
    idx (step T v l i) ∈ row T v l := by
  rw [visible hl]
  exact mem_image.mpr ⟨_,hi,rfl⟩

theorem see (hj : j ∈ row T v l) : T.visits v l ∧
    ∃ i ∈ T.ports (T.arrival v l), idx (step T v l i) = j := by
  by_cases h : T.visits v l
  · rw [visible h] at hj
    exact ⟨h,mem_image.mp hj⟩
  simp [row,h] at hj

theorem symmetric (hj : j ∈ row T v l) : idx l ∈ row T v (idx.symm j) := by
  obtain ⟨hl,i,hi,rfl⟩ := see hj
  obtain ⟨hv,he,hb⟩ := step_laws hl hi
  rw [Equiv.symm_apply_apply]
  have hs : T.back (T.arrival v l) i ∈ T.ports (T.arrival v (step T v l i)) :=
    he.symm ▸ T.incidence _ _ hi
  have h := mem hv hs
  rw [hb] at h
  exact h

def neighbors (T : Tree) (v : T.V) (i : ℕ) := row T v (idx.symm i)

@[simp] theorem near (T : Tree) (v : T.V) (l : List ℕ) :
    neighbors T v (idx l) = row T v l := by simp [neighbors]

theorem acyclic (T : Tree) (v : T.V) : Acyclic (neighbors T v) := by
  apply Prefix.forest
  · intro l j hj
    rw [near] at hj
    obtain ⟨_,k,_,rfl⟩ := see hj
    by_cases h : avoids k (T.itinerary v l)
    · exact Or.inl ⟨k,by rw [step,ite_eq_left h]⟩
    right
    induction l using List.reverseRecOn with
    | nil => exact (h trivial).elim
    | append_singleton l i _ => exact ⟨l,i,rfl,by rw [step,ite_eq_right h]; simp⟩
  intro l i hs
  rw [near] at hs ⊢
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
  have hv := (see hj).1
  obtain ⟨hl,hi,_⟩ := (T.visit_last _ _ _).mp hv
  exact (forward hv) ▸ mem hl hi

end
end Bethe.Tree.Numbering
