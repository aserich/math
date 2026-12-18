module
public import Bethe.MarkovBeliefs

@[expose] public section
namespace Bethe.Tree.Markov
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Labels
variable {T : Tree} {c w a b t W p q : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

abbrev Coloring := List ℕ → Bool
abbrev Words := Finset (List ℕ)

def Closed (A : Words) := ∀ l i, (l ++ [i]) ∈ A → l ∈ A

variable (T : Tree) (c : ℝ) (u : T.V → ℕ → ℝ)

theorem sample_last (v : T.V) (p : ℝ) (z : Orchard ℝ) (l : List ℕ) (i : ℕ) :
    sample T c u v p z (l++[i]) =
    draw (step T c u (T.arrival v l) i (sample T c u v p z l)) (z (l++[i])) := by
  induction l generalizing v p z with
  | nil => rfl
  | cons j l ih =>
    rw [List.cons_append,sample,ih,sample,arrival]
    rfl

/-- Root probability or conditional child probability given the specified
parent color. -/
def given (v : T.V) (p : ℝ) (d : Coloring) (l : List ℕ) :=
  if l = [] then p else
    step T c u (T.arrival v l.dropLast) (l.getLastD 0) (d l.dropLast)

@[simp] theorem given_root (v : T.V) (p : ℝ) (d : Coloring) : given T c u v p d [] = p := rfl
@[simp] theorem given_last (v : T.V) (p : ℝ) (d : Coloring) (l : List ℕ) (i : ℕ) :
    given T c u v p d (l++[i]) = step T c u (T.arrival v l) i (d l) := by
  simp [given]

def pattern (v : T.V) (p : ℝ) (A : Words) (d : Coloring) : Set (Orchard ℝ) :=
  {z | ∀ l ∈ A, sample T c u v p z l = d l}

def interval (p : ℝ) (s : Bool) : Set ℝ := {z | draw p z = s}

theorem int_true (p : ℝ) : interval p true = Set.Iic p := by
  ext z; simp [interval,draw]
theorem int_false (p : ℝ) : interval p false = (Set.Iic p)ᶜ := by
  ext z; simp [interval,draw]

theorem int_meas (p : ℝ) (s : Bool) : MeasurableSet (interval p s) := by
  cases s
  · rw [int_false];exact measurableSet_Iic.compl
  rw [int_true];exact measurableSet_Iic

theorem int_mass (hp : UnitProb p) (s : Bool) :
    unitLaw.real (interval p s) = Bethe.mass p s := by
  cases s
  · rw [int_false,measureReal_compl measurableSet_Iic,probReal_univ,cdf hp];rfl
  rw [int_true,cdf hp];rfl

theorem pattern_eq (v : T.V) (p : ℝ) {A : Words} (ha : Closed A) (d : Coloring) :
    pattern T c u v p A d = Set.pi (A : Set (List ℕ)) (fun l =>
      interval (given T c u v p d l) (d l)) := by
  ext z
  constructor
  · intro h l hl
    change draw (given T c u v p d l) (z l) = _
    rw [← h l hl]
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton m j _ =>
      rw [sample_last,h m (ha m j hl),given_last]
  intro h l hl
  induction l using List.reverseRecOn with
  | nil => exact h [] hl
  | append_singleton m j ih =>
    have hh := h (m++[j]) hl
    rw [sample_last,ih (ha m j hl)]
    dsimp only at hh
    rw [given_last] at hh
    exact hh

/-- The probability of every finite tree cylinder is a product of the
root mass and the single-edge conditional probabilities. Independence
here follows from the actual uniforms used by the covariance sum. -/
theorem cylinder_law (hc : 0 < c) (v : T.V) (hp : UnitProb p)
    {A : Words} (ha : Closed A) (d : Coloring) :
    law.real (pattern T c u v p A d) =
      ∏ l ∈ A, Bethe.mass (given T c u v p d l) (d l) := by
  rw [pattern_eq T c u _ _ ha,measureReal_def,law,copies,Measure.infinitePi_pi _
    (fun _ _ => int_meas _ _),ENNReal.toReal_prod]
  apply prod_congr rfl
  intro l _
  apply int_mass
  unfold given
  split
  · exact hp
  exact legal hc (T.hw _ _) _ _

end
end Bethe.Tree.Markov
