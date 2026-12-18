module
public import Bethe.WordPort

@[expose] public section
namespace Bethe.Tree.Numbering
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {T : Tree} {v : T.V} {l t s : List ℕ} {i j k : ℕ}


/-- Re-express a port itinerary at the adjacent root. -/
def turn (i j : ℕ) : List ℕ → List ℕ
  | [] => [j]
  | a::r => if a = i then r else j::a::r

theorem turn_back (hl : T.visits v l) :
    turn (T.back v i) i (turn i (T.back v i) l) = l := by
  cases l with
  | nil => simp [turn]
  | cons a r =>
    by_cases h : a = i
    · subst a
      have ha := ((T.visit_cons _ _ _).mp hl).2.2
      cases r with
      | nil => simp [turn]
      | cons b s => simp [turn,show b ≠ T.back v i from ha]
    simp [turn,h]

theorem turn_visit (hi : i ∈ T.ports v) (hl : T.visits v l) :
    T.visits (T.move v i) (turn i (T.back v i) l) ∧
    T.arrival (T.move v i) (turn i (T.back v i) l) = T.arrival v l := by
  cases l with
  | nil =>
    simp [turn,T.incidence _ _ hi,T.reverse _ _ hi,visits,walks,arrival]
  | cons a s =>
    by_cases h : a = i
    · subst a
      rw [turn,ite_eq_left rfl]
      exact ⟨((T.visit_cons _ _ _).mp hl).2.1,rfl⟩
    rw [turn,ite_eq_right h,T.visit_cons,T.reverse _ _ hi,T.twice _ _ hi]
    refine ⟨⟨T.incidence _ _ hi,hl,h⟩,?_⟩
    rw [arrival,T.reverse _ _ hi]

theorem turn_down (hi : i ∈ T.ports v) (hj : T.visits v (l++[j])) :
    turn i (T.back v i) (l++[j]) =
      step T (T.move v i) (turn i (T.back v i) l) j := by
  by_cases he : l = [] ∧ j = i
  · obtain ⟨he₁,he₂⟩ := he
    subst l j
    have hh := inward T (T.move v i) [] (T.back v i)
    simp [arrival,T.twice _ _ hi] at hh
    simpa [turn] using hh.symm
  have ha : turn i (T.back v i) (l++[j]) = turn i (T.back v i) l ++ [j] := by
    cases l with
    | nil => simp [turn,show j ≠ i from fun h => he ⟨rfl,h⟩]
    | cons a s => by_cases h : a = i <;> simp [turn,h]
  have hv := (turn_visit hi hj).1
  rw [ha] at hv ⊢
  exact (forward hv).symm

theorem turn_step (hi : i ∈ T.ports v) (hl : T.visits v l)
    (hj : j ∈ T.ports (T.arrival v l)) :
    turn i (T.back v i) (step T v l j) =
    step T (T.move v i) (turn i (T.back v i) l) j := by
  by_cases hh : avoids j (T.itinerary v l)
  · have hn := (T.visit_last _ _ _).mpr ⟨hl,hj,hh⟩
    rw [forward hn]
    exact turn_down hi hn
  induction l using List.reverseRecOn with
  | nil => exact (hh trivial).elim
  | append_singleton t a _ =>
    have : T.back (T.arrival v t) a = j := by
      simpa [T.itinerary_append,itinerary,avoids] using hh
    subst j
    obtain ⟨ht,ha,_⟩ := (T.visit_last _ _ _).mp hl
    obtain ⟨hv,he⟩ := turn_visit hi ht
    have hs := step_laws hv (i:=a) (by rwa [he])
    rw [inward,turn_down hi hl,← he,hs.2.2]

end
end Bethe.Tree.Numbering
