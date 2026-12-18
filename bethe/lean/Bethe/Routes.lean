module
public import Bethe.WalkBall
public import Bethe.Branch

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable (T : Tree) {v u : T.V} {l q : List ℕ} {i j : ℕ}

/-- End state and return itinerary of a vertex in the unfolding. -/
def arrival (v : T.V) : List ℕ → T.V
  | [] => v
  | i::l => arrival (T.move v i) l

def itinerary (v : T.V) : List ℕ → List ℕ
  | [] => []
  | i::l => itinerary (T.move v i) l ++ [T.back v i]

def visits (v : T.V) := T.walks v (T.ports v)
def avoids (i : ℕ) : List ℕ → Prop
  | [] => True
  | j::_ => j ≠ i

theorem avoids_append (i : ℕ) (l : List ℕ) (j : ℕ) :
    avoids i (l ++ [j]) ↔ avoids i l ∧ (l = [] → j ≠ i) := by
  cases l <;> simp [avoids]

theorem visit_cons (v : T.V) (i : ℕ) (l : List ℕ) :
    T.visits v (i::l) ↔ i ∈ T.ports v ∧ T.visits (T.move v i) l ∧ avoids (T.back v i) l := by
  cases l <;> simp [visits,walks,onward,avoids,and_assoc,and_comm,and_left_comm]

theorem arrival_append (v : T.V) (l q : List ℕ) :
    T.arrival v (l ++ q) = T.arrival (T.arrival v l) q := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => exact ih _

theorem itinerary_append (v : T.V) (l q : List ℕ) :
    T.itinerary v (l ++ q) = T.itinerary (T.arrival v l) q ++ T.itinerary v l := by
  induction l generalizing v with
  | nil => simp [itinerary,arrival]
  | cons i l ih => simp only [List.cons_append,itinerary,arrival,ih,List.append_assoc]

theorem visit_last (v : T.V) (l : List ℕ) (j : ℕ) :
    T.visits v (l ++ [j]) ↔ T.visits v l ∧
      j ∈ T.ports (T.arrival v l) ∧ avoids j (T.itinerary v l) := by
  induction l generalizing v with
  | nil => simp [visits,walks,arrival,itinerary,avoids]
  | cons i l ih =>
    rw [List.cons_append,T.visit_cons,ih,T.visit_cons,arrival,itinerary,avoids_append,avoids_append]
    have he : T.itinerary (T.move v i) l = [] ↔ l = [] := by
      cases l <;> simp [itinerary]
    rw [he,ne_comm (a:=j)]
    tauto

theorem reverse_visit (h : T.visits v l) :
    T.visits (T.arrival v l) (T.itinerary v l) ∧
    T.arrival (T.arrival v l) (T.itinerary v l) = v ∧
    T.itinerary (T.arrival v l) (T.itinerary v l) = l := by
  induction l generalizing v with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨hi,hl,ha⟩ := (T.visit_cons _ _ _).mp h
    obtain ⟨h₁,h₂,h₃⟩ := ih hl
    rw [arrival,itinerary,T.visit_last,T.arrival_append,T.itinerary_append,h₂,h₃]
    refine ⟨⟨h₁,T.incidence _ _ hi,ha⟩,T.reverse _ _ hi,?_⟩
    simp [itinerary,T.twice _ _ hi]

theorem marrival (l : List ℕ) : Measurable fun v => T.arrival v l := by
  induction l with
  | nil => exact measurable_id
  | cons i l ih => exact ih.comp (T.mm i)

scoped instance : MeasurableSpace (List ℕ) := ⊤
scoped instance : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

theorem mitinerary (l : List ℕ) : Measurable fun v => T.itinerary v l := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    exact meas_discrete (fun a : List ℕ × ℕ => a.1 ++ [a.2]) ((ih.comp (T.mm i)).prodMk (T.mr i))

theorem mvisits (l : List ℕ) : MeasurableSet {v | T.visits v l} := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons i l ih =>
    simp_rw [visit_cons]
    exact (T.mport i).inter ((ih.preimage (T.mm i)).inter
      ((Set.to_countable {j | avoids j l}).measurableSet.preimage (T.mr i)))

theorem ae_arrival {p : T.V → Prop} (hp : ∀ᵐ v ∂T.μ, p v) :
    ∀ᵐ v ∂T.μ, ∀ l, T.visits v l → p (T.arrival v l) := by
  rw [ae_all_iff]
  intro l
  induction l with
  | nil => exact hp.mono fun _ hv _ => hv
  | cons i l ih =>
    filter_upwards [T.ae_move ih] with v hv h
    obtain ⟨hi,hl,_⟩ := (T.visit_cons _ _ _).mp h
    exact hv i hi hl

end
end Bethe.Tree
