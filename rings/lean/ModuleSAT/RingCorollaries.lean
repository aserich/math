module
public import ModuleSAT.FieldFormula
public import ModuleSAT.TwoStatement
public import ModuleSAT.RingExamples

@[expose] public section
namespace ModuleSAT.FiniteRing
open Finset
noncomputable section

variable {R : Type} [CommRing R] [Fintype R] (P Q : Dist R) (k : ℕ)

/-- Obstructions with acyclic incidence on the sampled slots.
    Forest means every nonempty j-row subsystem uses at least (k-1)j+1
    distinct addresses. A minimum obstruction uses just one component. -/
def sizes := {l | ∃ n, ∃ B : Instance R R k n l,
  lawful (maps P) Q B univ ∧ forest B univ ∧ ¬ sat B}

theorem obstruction_size (hk : 2 ≤ k) {l : ℕ} (h : First (maps P) Q k l) :
    IsLeast (sizes P Q k) l ∧ alpha P Q k = 1 - 1/(l:ℝ) := by
  obtain ⟨B,hB⟩ := (h.optimum hk).1
  refine ⟨⟨⟨_,B,hB⟩,?_⟩,alpha_first P Q k h⟩
  rintro j ⟨_,C,hc,hf,hn⟩
  exact le_of_not_gt fun hj => hn ((solvable_univ C).mp
    (h.solves hk hf hc (by simpa using hj)))

theorem unblocked (hk : 2 ≤ k) : alpha P Q k = 1 ↔ sizes P Q k = ∅ := by
  classical
  rw [alpha_one]
  constructor
  · intro hn
    rw [first_iff hk,not_not,dual_exact _ _ (input_period R) (output_period R) hk] at hn
    apply Set.eq_empty_of_forall_notMem
    rintro l ⟨n,B,hl,hf,hb⟩
    obtain ⟨j,_,hj⟩ := hf.obstruction hk hl (mt (solvable_univ B).mp hb)
    exact hn ⟨j,hj⟩
  rintro he ⟨l,h⟩
  have hh := (obstruction_size P Q k hk h).1.1
  rw [he] at hh
  exact hh

/-- Gao and Morrison's Theorem 1.7 with their largest-root normalization. -/
theorem principal_dk [IsPrincipalIdealRing R] (hk : 3 ≤ k)
    (hc : A2 P Q k) (ha : alpha P Q k = 1) :
    beta P Q k = LargestRoot.dk k ∧ transition P Q k (LargestRoot.dk k) := by
  rw [LargestRoot.identity hk]
  exact principal P Q k hk hc ha

end
end ModuleSAT.FiniteRing
