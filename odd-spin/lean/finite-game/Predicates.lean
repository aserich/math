import Optimum

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace CSP

open Counts Bulk Fusion

variable {κ : Type} {p n : ℕ}

/-- A finite family of predicates. The disorder chooses its index uniformly. -/
abbrev Predicate (κ : Type) (p : ℕ) := κ → (Fin (p+1) → Spin) → Bool

def score (T : Predicate κ p) : Table κ p := fun a x => if T a x then 1 else 0

def holds (T : Predicate κ p) (σ : Config n) (a : Counts.Bond (Labels κ p) n p) :=
  T a.1.1 (fun i => mask (a.1.2 i) (σ (a.2 i)))

def maxCount (T : Predicate κ p) (xs : Instance κ n p) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun σ => xs.countP (holds T σ))

theorem score_bound (T : Predicate κ p) : Admissible (score T) := by
  intro e s
  unfold score
  split_ifs <;> norm_num

lemma objective_count (T : Predicate κ p) (xs : Instance κ n p) (σ : Config n) :
    objective (score T) xs σ = xs.countP (holds T σ) := by
  induction xs with
  | nil => simp [objective]
  | cons a xs ih =>
    rw [show objective (score T) (a::xs) σ =
      (if holds T σ a then 1 else 0) + objective (score T) xs σ from rfl,ih,
      List.countP_cons,Nat.cast_add]
    split_ifs <;> simp [add_comm]

theorem optimum_count (T : Predicate κ p) (xs : Instance κ n p) :
    opt (score T) xs = maxCount T xs := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro σ h
    rw [objective_count]
    exact Nat.cast_le.mpr (Finset.le_sup' (fun s => xs.countP (holds T s)) h)
  · obtain ⟨σ,h,hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun s => xs.countP (holds T s))
    rw [maxCount,hs,← objective_count]
    exact Finset.le_sup' _ h

variable [Fintype κ] [Nonempty κ] {d : ℝ≥0}

theorem distinct_csp {F : Table κ p} (h : Admissible F) (hd : 0 < d) (fixed : Bool) :
    Tendsto (fun n => Ground.error fixed d n (Ground.distinctLaw n p)
      (opt F) (solution F d)) atTop (𝓝 0) :=
  Ground.use_distinct d fixed _ (fun _ => opt F) (fun n => opt_regular n h)
    (max_csp h hd true)

theorem max_predicate (T : Predicate κ p) (hd : 0 < d) (fixed : Bool) :
    let V := solution (score T) d
    Tendsto (fun n => Ground.error fixed d n (Counts.bondLaw n p)
      (fun xs => (maxCount T xs : ℝ)) V) atTop (𝓝 0) ∧
    Tendsto (fun n => Ground.error fixed d n (Ground.distinctLaw n p)
      (fun xs => (maxCount T xs : ℝ)) V) atTop (𝓝 0) := by
  have hh (n : ℕ) : (fun xs : Instance κ n p => (maxCount T xs : ℝ)) =
    opt (score T) := funext fun xs => (optimum_count _ _).symm
  dsimp only
  simp_rw [hh]
  exact ⟨max_csp (score_bound T) hd fixed,distinct_csp (score_bound T) hd fixed⟩

/-- At least one literal is true. -/
def disjunction (p : ℕ) : Predicate Unit p :=
  fun _ x => decide (∃ i, x i = true)

theorem max_three_sat (hd : 0 < d) :
    let T := disjunction 2
    Tendsto (fun n => sampling (Ground.distinctLaw n 2) ⌊(d:ℝ)*n⌋₊
      (fun xs => |(maxCount T xs:ℝ) - n*solution (score T) d|) / n) atTop (𝓝 0) :=
  (max_predicate (disjunction 2) hd true).2

#print axioms max_predicate
#print axioms max_three_sat

end CSP


end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
