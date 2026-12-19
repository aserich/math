-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ContactRobust

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


variable {Ω Λ I : Type} [Fintype Ω] [Fintype Λ]
    {A : I → Type} [∀ i, Fintype (A i)]
    {k : ℕ}

def pivot (Ω Λ Γ : Type) : ((Ω × Λ) × Γ) ≃ ((Ω × Γ) × Λ) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma pivot_tower (b : Fin k → I) (L : ℕ)
    (T : KernelTower Ω L) (U : KernelTower Λ L)
    (Q : (i : I) → Fin L → FiniteLaw (A i)) :
    KernelTower.transport (pivot Ω Λ (Row (A := A) b)) L
      (tower b L (KernelTower.prod L T U) Q) =
    KernelTower.prod L (tower b L T Q) U := by
  induction L with
  | zero => rfl
  | succ L ih =>
    apply Prod.ext
    · apply FiniteLaw.eq_of_weights
      intro z
      change (T.1.weight z.1.1 * U.1.weight z.2) *
          (FiniteLaw.pi (fun i => Q (b i) 0)).weight z.1.2 =
        (T.1.weight z.1.1 * (FiniteLaw.pi (fun i => Q (b i) 0)).weight z.1.2) * U.1.weight z.2
      ring
    · funext z
      exact ih (T.2 z.1.1) (U.2 z.2) (fun i j => Q i j.succ)

omit [Fintype Ω] [Fintype Λ] [∀ i, Fintype (A i)] in
lemma pivot_paths (b : Fin k → I) (L : ℕ)
    (y : FinitePath ((Ω × Λ) × Row (A := A) b) L) :
    let z := pathEquiv (pivot Ω Λ (Row (A := A) b)) L y
    physical b L (pathFst L z) = pathFst L (physical b L y) ∧
    pathSnd L z = pathSnd L (physical b L y) ∧
    ∀ q, mark q L (pathFst L z) = mark q L y := by
  induction L with
  | zero => exact ⟨rfl,rfl,fun _ => rfl⟩
  | succ L ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih y.2
    exact ⟨congrArg (Prod.mk y.1.1.1) h₁,congrArg (Prod.mk y.1.1.2) h₂,
      fun i => congrArg (Prod.mk (y.1.2 i)) (h₃ i)⟩

theorem expand_right (b : Fin k → I) (L : ℕ)
    (T : KernelTower Ω L) (U : KernelTower Λ L)
    (Q : (i : I) → Fin L → FiniteLaw (A i)) (m : Fin L → ℝ)
    (H : FinitePath Ω L → ℝ)
    (g : (i : I) → FinitePath Ω L → FinitePath (A i) L → ℝ)
    (C : FinitePath Ω L → FinitePath Λ L → ℝ) :
    root (KernelTower.prod L T U) Q m (fun w =>
      H (pathFst L w) + C (pathFst L w) (pathSnd L w)) b
      (fun i w => g i (pathFst L w)) - root T Q m H b g =
    backwardLog L (KernelTower.prod L
      (tilt L (tower b L T Q) m (HeterogeneousMarks.logWeight H b g)) U) m
      (fun y => C (physical b L (pathFst L y)) (pathSnd L y)) := by
  let W := HeterogeneousMarks.logWeight H b g
  let D := fun y : FinitePath ((Ω × Row (A := A) b) × Λ) L =>
    C (physical b L (pathFst L y)) (pathSnd L y)
  have he : root (KernelTower.prod L T U) Q m (fun w =>
      H (pathFst L w) + C (pathFst L w) (pathSnd L w)) b
      (fun i w => g i (pathFst L w)) =
      backwardLog L (KernelTower.prod L (tower b L T Q) U) m
        (fun y => W (pathFst L y) + D y) := by
    rw [← pivot_tower b L T U Q, backwardLog_transport]
    unfold root
    congr 1
    funext y
    obtain ⟨h₁,h₂,h₃⟩ := pivot_paths b L y
    simp only [Function.comp_apply,W,D,HeterogeneousMarks.logWeight,h₁,h₂,h₃]
    ring
  rw [he]
  change _ - backwardLog L (tower b L T Q) m W = _
  rw [← backwardLog_prod_fst L (tower b L T Q) U m W,
    KernelTower.insertion,KernelTower.tilt_prod_fst]

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
