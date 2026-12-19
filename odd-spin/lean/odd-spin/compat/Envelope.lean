-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import GramLaw

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Fusion

open PartOneProof.Kernel

structure Block (n : ℕ) where
  α : Type
  [finite : Fintype α]
  T : KernelTower α n
  A : FinitePath α n → Spin → ℝ

attribute [instance] Block.finite

variable {n : ℕ}

def product (x y : Block n) : Block n where
  α := x.α × y.α
  T := KernelTower.prod n x.T y.T
  A w s := x.A (pathFst n w) s + y.A (pathSnd n w) s

def rev (x : Block n) : Block n := { x with A := fun w s => x.A w (!s) }

def leafLog (a : Spin → ℝ) :=
  Real.log ((Real.exp (a true) + Real.exp (a false))/2)

def score (m : Fin n → ℝ) (x : Block n) :=
  backwardLog n x.T m (fun w => leafLog (x.A w))

def gap (m : Fin n → ℝ) (x y : Block n) :=
  score m x + score m y - score m (product x (rev y))

def kernel (m : Fin n → ℝ) (q : ℝ) (x y : Block n) :=
  1 - Real.exp (-q*gap m x y)

def magnet (x : Block 0) :=
  let a := Real.exp (x.A () true)
  let b := Real.exp (x.A () false)
  (a-b)/(a+b)

lemma magnet_lt (x : Block 0) : |magnet x| < 1 := by
  dsimp only [magnet]
  have ha := Real.exp_pos (x.A () true)
  have hb := Real.exp_pos (x.A () false)
  rw [abs_div,abs_of_pos (add_pos ha hb),div_lt_iff₀ (add_pos ha hb),one_mul,abs_lt]
  constructor <;> linarith

lemma ratio (m : Fin n → ℝ) (q : ℝ) (x y : Block n) :
    Real.exp (-q*gap m x y) = Real.exp (q*score m (product x (rev y))) /
      (Real.exp (q*score m x)*Real.exp (q*score m y)) := by
  rw [← Real.exp_add,← Real.exp_sub]
  unfold gap; congr 1; ring

lemma zero_ratio (m : Fin 0 → ℝ) (x y : Block 0) :
    Real.exp (-1*gap m x y) = 1 - magnet x * magnet y := by
  have he (z : Block 0) :
      Real.exp (1*score m z) = (Real.exp (z.A () true) + Real.exp (z.A () false))/2 := by
    rw [one_mul]
    exact Real.exp_log (by positivity)
  rw [ratio,he,he,he]
  simp only [product,rev,pathFst,pathSnd,Bool.not_true,Bool.not_false,Real.exp_add,magnet]
  field_simp
  ring

def child (x : Block (n+1)) (a : x.α) : Block n where
  α := x.α
  T := x.T.2 a
  A w := x.A (a,w)

def tail (m : Fin (n+1) → ℝ) := fun j : Fin n => m j.succ

def energy (m : Fin (n+1) → ℝ) (x : Block (n+1)) (a : x.α) :=
  score (tail m) (child x a)

lemma score_step (m : Fin (n+1) → ℝ) (x : Block (n+1)) :
    score m x = x.T.1.logMean (m 0) (energy m x) := rfl

lemma score_exp (m : Fin (n+1) → ℝ) (hm : 0 < m 0) (x : Block (n+1)) :
    Real.exp (m 0*score m x) = x.T.1.expMoment (m 0) (energy m x) := by
  rw [score_step,FiniteLaw.logMean,mul_div_cancel₀ _ hm.ne',Real.exp_log (FiniteLaw.expMoment_pos ..)]

def tilted (m : Fin (n+1) → ℝ) (x : Block (n+1)) :=
  x.T.1.tilt (m 0) (energy m x)

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
