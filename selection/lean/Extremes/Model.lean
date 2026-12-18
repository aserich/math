module
public import Extremes.Descending
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


/-- Three independent checks in one strictly positive rate table. -/
def blocks : Finset (Finset (Fin 15)) :=
  {{0,1},{2,3},{4,5,6,7,8,9,10,11,12,13,14}}

def signal : ℝ := 499999/500000
def rates := interactionRate signal blocks

theorem ok : signal ∈ Set.Ico (0:ℝ) 1 := by constructor <;> norm_num [signal]

theorem positive (z : Fin 15 → Bool) : 0 < rates z := table_pos ok blocks z

theorem nn : 0 ≤ rates := fun z => (positive z).le

theorem legal : System blocks := by
  constructor
  · simp only [Apart,blocks,forall_mem_insert,mem_singleton,forall_eq]
    decide
  · simp only [blocks,forall_mem_insert,mem_singleton,forall_eq]
    decide

theorem total : Covers blocks := by
  simp only [Covers,blocks,exists_mem_insert,mem_singleton,exists_eq_left]
  decide

theorem degree (a : ℝ) : influence blocks a = 4*a+11*a^10 := by
  simp (disch := decide) only [influence,blocks,sum_insert,sum_singleton,card_insert_of_notMem,card_singleton]
  norm_num
  ring

theorem cost (a : ℝ) :
    penalty blocks a = 3 - (2*a^2 + a^11) - (1-a)*(4*a+11*a^10) := by
  rw [penalty,degree]
  simp (disch := decide) only [blocks,sum_insert,sum_singleton,card_insert_of_notMem,card_singleton]
  norm_num
  ring

end
end Selection.Extremes
