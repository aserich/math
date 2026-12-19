-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Insert

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


attribute [local instance] carrierMeasurable carrierBorel

variable {p : ℕ} {Ω : Type} [Fintype Ω] {α : Fin p → Type} [∀ i,Fintype (α i)]

def deliver (L : ℕ) (D : (i : Fin p) → FinitePath (α i) L → ℝ)
    (y : FinitePath ((i : Fin p) → α i) (L+1)) (i : Fin p) :=
  D i (FinitePath.proj L (pathPrefix L y) i)

def localCost (L : ℕ) (D : (i : Fin p) → FinitePath (α i) L → ℝ)
    (j : Fin (p+1)) (θ : Interaction (p+1)) (V : FinitePath Ω (L+1) → Spin)
    (z : FinitePath (Ω × ((i : Fin p) → α i)) (L+1)) :=
  lastCost θ j (V (pathFst _ z)) (deliver L D (pathSnd _ z))

theorem unary_realize (a : (i : Fin p) → α i) (j : Fin (p+1)) (θ : Interaction (p+1))
    (L : ℕ) (T : KernelTower Ω (L+1))
    (V : FinitePath Ω (L+1) → Spin)
    (U : (i : Fin p) → KernelTower (α i) L) (D : (i : Fin p) → FinitePath (α i) L → ℝ)
    (m : Fin (L+1) → ℝ) (hm : ∀ i, 0 < m i) (hl : m (Fin.last L) = 1)
    (hV : TerminalInterior L T (fun y => spin (V y))) :
    backwardLog (L+1) (KernelTower.prod _ T (pad a L (KernelTower.pi L U))) m
      (localCost L D j θ V) =
    DilutedSpinGlass.logMean L (FiniteLaw.spinLog θ) (fun i => m i.castSucc)
      (join j (encode L T (fun y => spin (V y))) (fun i => realEncode L (U i) (D i))) := by
  induction L with
  | zero =>
    change (T.1.bind (fun _ => FiniteLaw.point a)).logMean (m 0)
      (fun z => lastCost θ j (V (z.1,())) (fun i => D i ())) = _
    rw [show m 0 = 1 from hl, FiniteLaw.logMean_bind_fst T.1 (FiniteLaw.point a)
      _ (fun x => lastCost θ j (V (x,())) (fun i => D i ()))]
    exact last_mean T.1 (fun x => V (x,())) θ j (fun i => D i ()) hV
  | succ L ih =>
    let g := fun z : Fin (p+1) → Hierarchy L =>
      DilutedSpinGlass.logMean L (FiniteLaw.spinLog θ) (fun i => m i.castSucc.succ) z
    let x := fun b : Ω => encode L (T.2 b) (fun y => spin (V (b,y)))
    let v := fun i b => realEncode L ((U i).2 b) (fun y => D i (b,y))
    let P := T.1
    let Q := fun i => (U i).1
    let C := ∑ t, |θ t|
    have hc : ∀ t, |θ t| ≤ C := fun t =>
      Finset.single_le_sum (fun u _ => abs_nonneg (θ u)) (Finset.mem_univ t)
    have hg : Continuous g ∧ ∀ z, |g z| ≤ C :=
      logMean_continuous_bound L _ (FiniteLaw.spinLog_continuous θ)
        (FiniteLaw.spinLog_bound _ hc) _ (fun i => hm i.castSucc.succ)
    have hf : Continuous (fun z => Real.exp (m 0*g z)) := (continuous_const.mul hg.1).rexp
    have hb (z) : |Real.exp (m 0*g z)| ≤ Real.exp (m 0*C) := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (hg.2 z)) (hm 0).le)
    let G := fun b : Ω × ((i : Fin p) → α i) =>
      backwardLog (L+1)
        (KernelTower.prod _ (T.2 b.1) (pad a L (KernelTower.pi L (fun i => (U i).2 (b.2 i)))))
        (fun i => m i.succ)
        (localCost L (fun i y => D i (b.2 i,y)) j θ (fun y => V (b.1,y)))
    have hd (b : Ω × ((i : Fin p) → α i)) :
        G b = g (join j (x b.1) (fun i => v i (b.2 i))) :=
      ih (T.2 b.1) (fun y => V (b.1,y)) (fun i => (U i).2 (b.2 i))
        (fun i y => D i (b.2 i,y)) (fun i => m i.succ) (fun i => hm i.succ)
        (by simpa only [Fin.succ_last] using hl) (hV b.1)
    change Real.log ((P.bind (fun _ => FiniteLaw.pi Q)).expect (fun b => Real.exp (m 0*G b))) /
      m 0 = Real.log (∫ z, Real.exp (m 0*g z) ∂Measure.pi (fun i =>
        (join j (P.asProbability x) (fun k => (Q k).asProbability (v k)) i).toMeasure)) / m 0
    rw [insert_integral j P Q x v _ hf hb, FiniteLaw.expect_bind]
    simp only [hd]

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
