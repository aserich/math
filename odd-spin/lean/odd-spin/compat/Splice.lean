-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Source

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {p L : ℕ} {Ω : Type} [Fintype Ω] {α : Fin p → Type} [∀ i,Fintype (α i)]

lemma nested_log {Γ : Type} [Fintype Γ] (P : FiniteLaw Ω) (Q : FiniteLaw Γ)
    (F : Ω × Γ → ℝ) :
    (P.bind (fun _ => Q)).logMean 1 F = P.logMean 1 (fun a => Q.logMean 1 (fun b => F (a,b))) := by
  simp only [FiniteLaw.logMean,div_one]
  change _ = Real.log (P.expect (fun a => Real.exp (1*Real.log (Q.expMoment 1 (fun b => F (a,b))))))
  simp_rw [one_mul,Real.exp_log (FiniteLaw.expMoment_pos ..)]
  simp only [FiniteLaw.expMoment,FiniteLaw.expect_bind,one_mul]

lemma last_splice (P : FiniteLaw Ω) (V : Ω → Spin)
    (Q : (i : Fin p) → FiniteLaw (α i)) (W : (i : Fin p) → α i → Spin)
    (θ : Interaction (p+1)) (j : Fin (p+1))
    (hv : P.expect (fun a => spin (V a)) ∈ Set.Ioo (-1) 1)
    (hw : ∀ i, (Q i).expect (fun a => spin (W i a)) ∈ Set.Ioo (-1) 1) :
    (P.bind (fun _ => FiniteLaw.pi Q)).logMean 1
      (fun z => θ (join j (V z.1) (fun i => W i (z.2 i)))) =
      FiniteLaw.spinLog θ (join j (Real.artanh (P.expect (fun a => spin (V a))))
        (fun i => Real.artanh ((Q i).expect (fun a => spin (W i a))))) := by
  rw [nested_log,← last_mean P V _ _ _ hv]
  congr 1; funext a
  refine (FiniteLaw.logMean_pi_spin Q W (fun t => θ (join j (V a) t)) hw).trans ?_
  unfold lastCost FiniteLaw.logMean
  simp only [FiniteLaw.expMoment,one_mul,div_one,FiniteLaw.expect,FiniteLaw.pi,qLaw,FiniteLaw.spinLog]
  congr 2
  ext; simp

theorem splice (j : Fin (p+1)) (θ : Interaction (p+1)) (L : ℕ)
    (T : KernelTower Ω (L+1)) (V : FinitePath Ω (L+1) → Spin)
    (U : (i : Fin p) → KernelTower (α i) (L+1))
    (W : (i : Fin p) → FinitePath (α i) (L+1) → Spin)
    (m : Fin (L+1) → ℝ) (hm : ∀ i, 0 < m i) (hl : m (Fin.last L) = 1)
    (hV : TerminalInterior L T (fun y => spin (V y)))
    (hW : ∀ i, TerminalInterior L (U i) (fun y => spin (W i y))) :
    backwardLog _ (KernelTower.prod _ T (KernelTower.pi _ U)) m
      (fun z => θ (join j (V (pathFst _ z))
        (fun i => W i (FinitePath.proj _ (pathSnd _ z) i)))) =
    DilutedSpinGlass.logMean L (FiniteLaw.spinLog θ) (fun i => m i.castSucc)
      (join j (encode L T (fun y => spin (V y))) (fun i => encode L (U i) (fun y => spin (W i y)))) := by
  induction L with
  | zero =>
    change (T.1.bind (fun _ => FiniteLaw.pi (fun i => (U i).1))).logMean (m 0)
      (fun z => θ (join j (V (z.1,())) (fun i => W i (z.2 i,())))) = _
    rw [show m 0 = 1 from hl]
    exact last_splice T.1 (fun a => V (a,())) (fun i => (U i).1)
      (fun i a => W i (a,())) θ j hV hW
  | succ L ih =>
    let g := fun z : Fin (p+1) → Hierarchy L =>
      DilutedSpinGlass.logMean L (FiniteLaw.spinLog θ) (fun i => m i.castSucc.succ) z
    let x := fun b : Ω => encode L (T.2 b) (fun y => spin (V (b,y)))
    let v := fun i b => encode L ((U i).2 b) (fun y => spin (W i (b,y)))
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
      backwardLog (L+1) (KernelTower.prod _ (T.2 b.1)
        (KernelTower.pi _ (fun i => (U i).2 (b.2 i)))) (fun i => m i.succ)
          (fun z => θ (join j (V (b.1,pathFst _ z))
            (fun i => W i (b.2 i,FinitePath.proj _ (pathSnd _ z) i))))
    have hd (b : Ω × ((i : Fin p) → α i)) :
        G b = g (join j (x b.1) (fun i => v i (b.2 i))) :=
      ih (T.2 b.1) (fun y => V (b.1,y)) (fun i => (U i).2 (b.2 i))
        (fun i y => W i (b.2 i,y)) (fun i => m i.succ) (fun i => hm i.succ)
        (by simpa only [Fin.succ_last] using hl) (hV b.1) (fun i => hW i (b.2 i))
    change Real.log ((P.bind (fun _ => FiniteLaw.pi Q)).expect (fun b => Real.exp (m 0*G b))) /
      m 0 = Real.log (∫ z, Real.exp (m 0*g z) ∂Measure.pi (fun i =>
        (join j (P.asProbability x) (fun k => (Q k).asProbability (v k)) i).toMeasure)) / m 0
    rw [insert_integral j P Q x v _ hf hb, FiniteLaw.expect_bind]
    simp only [hd]

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
