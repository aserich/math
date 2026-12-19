import StationaryFormula

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

variable {p N : ℕ}

def value (σ : Config N) (a : Counts.Bond Spin N p) : ℝ :=
  spin a.1 * ∏ j, spin (σ (a.2 j))

def total (xs : List (Counts.Bond Spin N p)) (σ : Config N) := (xs.map (value σ)).sum

def best (xs : List (Counts.Bond Spin N p)) :=
  Finset.univ.sup' Finset.univ_nonempty (total xs)

def satisfied (σ : Config N) (a : Counts.Bond Spin N p) : Bool := decide (value σ a = 1)

/-- The actual number of XOR equations that can be simultaneously satisfied. -/
def maxXOR (xs : List (Counts.Bond Spin N p)) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun σ => xs.countP (satisfied σ))

lemma value_abs (σ : Config N) (a : Counts.Bond Spin N p) : |value σ a| = 1 := by
  simp [value,abs_mul,Finset.abs_prod,abs_spin]

lemma total_eq (xs : List (Counts.Bond Spin N p)) (σ : Config N) :
    total xs σ = 2*(xs.countP (satisfied σ):ℝ) - xs.length := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    rw [show total (a::xs) σ = value σ a + total xs σ from rfl,ih,
      List.countP_cons,List.length_cons,Nat.cast_succ,Nat.cast_add]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (value_abs σ a) with h|h <;>
      norm_num [satisfied,h] <;> ring

lemma solution_eq (xs : List (Counts.Bond Spin N p)) :
    best xs = 2*(maxXOR xs:ℝ) - xs.length := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro σ h
    rw [total_eq]
    have ht : xs.countP (satisfied σ) ≤ maxXOR xs :=
      Finset.le_sup' (fun s => xs.countP (satisfied s)) h
    gcongr
  · obtain ⟨σ,h,hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun s => xs.countP (satisfied s))
    rw [maxXOR,hs,← total_eq]
    exact Finset.le_sup' _ h

lemma best_regular (N p : ℕ) : Regular (best (N:=N) (p:=p)) 1 := by
  refine ⟨zero_le_one,?_,?_,?_⟩
  · intro xs ys h
    unfold best
    rw [show total xs = total ys from funext (fun σ => (h.map (value σ)).sum_eq)]
  · intro a xs
    refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ?_,sub_le_iff_le_add.mpr ?_⟩
    · apply Finset.sup'_le
      intro σ h
      rw [show total (a::xs) σ = value σ a + total xs σ from rfl]
      exact add_le_add (le_abs_self _ |>.trans (value_abs σ a).le) (Finset.le_sup' _ h)
    · apply Finset.sup'_le
      intro σ h
      have h₁ : total (a::xs) σ ≤ best (a::xs) := Finset.le_sup' _ h
      rw [show total (a::xs) σ = value σ a + total xs σ from rfl] at h₁
      linarith [(abs_le.mp (value_abs σ a).le).1]
  · obtain ⟨σ,_,hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (total (p:=p) (N:=N) [])
    rw [best,hs]; simp [total]

lemma xor_regular (N p : ℕ) :
    Regular (fun xs : List (Counts.Bond Spin N p) => (maxXOR xs:ℝ)) 1 := by
  have hh := best_regular N p
  refine ⟨zero_le_one,?_,?_,?_⟩
  · intro xs ys h
    have hu := hh.order h
    rw [solution_eq,solution_eq,h.length_eq] at hu
    linarith
  · intro a xs
    have hu := hh.cost a xs
    rw [solution_eq,solution_eq,List.length_cons,Nat.cast_succ] at hu
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  · simp [maxXOR]

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
