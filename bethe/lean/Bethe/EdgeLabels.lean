module
public import Bethe.ComponentVolume
public import Bethe.Seeds

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels Address
variable (T : Tree) {v u : T.V} {l q : List ℕ} {i j : ℕ}

/-- Each non-root vertex indexes its incoming edge, once. -/
abbrev TreeEdge (v : T.V) := {l : List ℕ // T.visits v l ∧ l ≠ []}

def edgeWord (v : T.V) : List ℕ → Address
  | [] => []
  | i::l => T.letter v i :: edgeWord (T.move v i) l

theorem word_ports (v : T.V) (l : List ℕ) : (T.edgeWord v l).map Prod.fst = l := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => simp [edgeWord,ih]

theorem edgeWord_inj (v : T.V) :
    Function.Injective (fun e : T.TreeEdge v => T.edgeWord v e.val) := by
  intro e f h
  exact Subtype.ext ((T.word_ports v _).symm.trans ((congrArg (List.map Prod.fst) h).trans
    (T.word_ports _ _)))

def edgeDraw (v : T.V) (z : Ω) (e : T.TreeEdge v) := z (T.edgeWord v e.val)

/-- At each fixed underlying tree the pair read on each edge has law
Lebesgue² and the entire family has the product law. -/
theorem iid_edges (v : T.V) :
    MeasurePreserving (T.edgeDraw v) law
      (Measure.infinitePi (fun _ : T.TreeEdge v => labelLaw)) :=
  ⟨Measurable.of_eval (fun _ => measurable_pi_apply _),
    Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ => labelLaw) (T.edgeWord_inj v)⟩

theorem seeds_fst (x : T.V × Ω) (l : List ℕ) :
    (T.seeds.arrival x l).1 = T.arrival x.1 l := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih (T.hop x i)

/-- The re-rooting implementation reads the very same independent label
at the remote endpoint of every nonbacktracking prefix. -/
theorem read_path (x : T.V × Ω) (h : T.visits x.1 (l ++ [i])) :
    T.read (T.seeds.arrival x l) i = x.2 (T.edgeWord x.1 (l ++ [i])) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [List.cons_append,T.visit_cons] at h
    change T.read (T.seeds.arrival (T.hop x j) l) i =
      x.2 (T.letter x.1 j :: T.edgeWord (T.move x.1 j) (l ++ [i]))
    rw [ih (T.hop x j) h.2.1]
    have hn (k : ℕ) (a : k ≠ T.back x.1 j) :
        T.letter (T.move x.1 j) k ≠ (T.letter x.1 j).swap :=
      fun he => a (congrArg Prod.fst he)
    cases l with
    | nil =>
      exact congrArg x.2 (jump_forward (hn _ h.2.2) [])
    | cons k l =>
      exact congrArg x.2 (jump_forward (hn k h.2.2)
        (T.edgeWord (T.move (T.move x.1 j) k) (l ++ [i])))

variable {T}

theorem Decision.walk_end (F : T.Decision) (x : T.V × Ω) (l : List ℕ) :
    F.opened.arrival x l = T.seeds.arrival x l ∧
    F.opened.itinerary x l = T.itinerary x.1 l := by
  induction l generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    exact ⟨(ih (T.hop x i)).1,congrArg (· ++ [T.back x.1 i]) (ih (T.hop x i)).2⟩

theorem Decision.initial (F : T.Decision) (x : T.V × Ω) {l : List ℕ}
    (h : F.opened.visits x l) : T.visits x.1 l := by
  induction l generalizing x with
  | nil => exact trivial
  | cons i l ih =>
    obtain ⟨hi,hl,ha⟩ := (F.opened.visit_cons _ _ _).mp h
    exact (T.visit_cons _ _ _).mpr ⟨(F.mem.mp hi).1,ih (T.hop x i) hl,ha⟩

theorem Decision.edge_condition (F : T.Decision) (x : T.V × Ω) (h : T.visits x.1 (l ++ [i])) :
    F.opened.visits x (l ++ [i]) ↔ F.opened.visits x l ∧
      (x.2 (T.edgeWord x.1 (l ++ [i]))).2 ≤ F.p (T.seeds.arrival x l) i := by
  erw [F.opened.visit_last,(F.walk_end x l).1,(F.walk_end x l).2,F.mem,kept,toss,
    T.read_path x h,T.seeds_fst]
  obtain ⟨_,hi,ha⟩ := (T.visit_last _ _ _).mp h
  simp [hi,ha]

end
end Bethe.Tree
