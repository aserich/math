module
public import Selection.Checks

@[expose] public section
namespace Selection.Xor
open Real Finset MeasureTheory Filter Topology
noncomputable section

/-- Ordered interaction. The first bit of the source is compared with the
    second bit of the target. Each vertex has both bits. -/
abbrev Bits := Bool × Bool
def prior := Dist.uniform Bits
def W (a : ℝ) (z : Fin 2 → Bits) := if (z 0).1 = (z 1).2 then 1+a else 1-a
def oneBit (i : Bool) := (atom i).prod (Dist.uniform Bool)
def trial := lawOf prior (draw (Dist.uniform Bool) oneBit)

variable {a t : ℝ}

theorem bounded (ha : a ∈ Set.Icc (0:ℝ) 1) (z : Fin 2 → Bits) :
    W a z ∈ Set.Icc (0:ℝ) 2 := by
  unfold W
  split <;> constructor <;> linarith [ha.1,ha.2]

theorem uniform_E (f : Bits → ℝ) :
    prior.E f = (f (true,true)+f (true,false)+ (f (false,true)+f (false,false)))/4 := by
  simp [prior,Dist.uniform_E,Fintype.sum_prod_type,Bits]

theorem fair (x : Bits) : prior x = 1/4 := by
  change (Fintype.card Bits : ℝ)⁻¹ = _
  simp [Bits]

theorem trial_eval {f : Dist Bits → ℝ} (hf : Continuous f) :
    av trial f = (f (oneBit true)+f (oneBit false))/2 := by
  rw [trial,mixture_eq _ _ _ hf,Dist.uniform_E,Fintype.sum_bool]
  norm_num

theorem admissible : Bary prior trial := by
  intro i
  rw [trial_eval (Dist.continuous_apply i),fair]
  rcases i with ⟨i,j⟩
  have hu : Dist.uniform Bool j = 1/2 := by
    change (Fintype.card Bool : ℝ)⁻¹ = _
    simp
  cases i <;> norm_num [oneBit,Dist.prod_apply,hu,atom_apply]

theorem pair_formula (F : (Fin 2 → Bits) → ℝ) (u : Fin 2 → Dist Bits) :
    multi F u = (u 0).E fun x => (u 1).E fun y => F ![x,y] := by
  rw [multi,← (finTwoArrowEquiv Bits).symm.sum_comp,Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two,Dist.E,mul_sum,← mul_assoc]
  rfl

def source (a : ℝ) (p : Dist Bits) (x : Bits) :=
  p.E fun y => if x.1 = y.2 then 1+a else 1-a
def target (a : ℝ) (p : Dist Bits) (y : Bits) :=
  p.E fun x => if x.1 = y.2 then 1+a else 1-a

theorem first (a : ℝ) (u : Fin 2 → Dist Bits) :
    slice (W a) u 0 = source a (u 1) := by
  funext x
  simp [slice,pair_formula,Dist.atom_E,source,W]

theorem second (a : ℝ) (u : Fin 2 → Dist Bits) :
    slice (W a) u 1 = target a (u 0) := by
  funext y
  simp [slice,pair_formula,Dist.atom_E,target,W]

theorem incoming (a t : ℝ) (μ : Trial Bits) (f : (Bits → ℝ) → ℝ) :
    messages t (W a) μ f = t * (av μ (fun p => f (source a p)) +
      av μ (fun p => f (target a p))) := by
  simp [messages,Fin.sum_univ_two,batch,first,second,Fin.cons_zero]

end
end Selection.Xor

