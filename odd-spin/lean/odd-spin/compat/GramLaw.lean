-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Feature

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

variable {α β : Type} [Fintype α] [Fintype β]

lemma exp_tilt (P : FiniteLaw α) (m : ℝ) (f g : α → ℝ) :
    (P.tilt m f).expect g = P.expect (fun a => Real.exp (m*f a)*g a) / P.expMoment m f := by
  simp only [FiniteLaw.expect,FiniteLaw.tilt,div_mul_eq_mul_div,Finset.sum_div,mul_assoc]

lemma tilt_pair (P : FiniteLaw α) (Q : FiniteLaw β) (m : ℝ)
    (f : α → ℝ) (g : β → ℝ) (h : α → β → ℝ) :
    (P.tilt m f).expect (fun x => (Q.tilt m g).expect (h x)) =
     P.expect (fun x => Q.expect (fun y => Real.exp (m*f x)*Real.exp (m*g y)*h x y)) /
        (P.expMoment m f * Q.expMoment m g) := by
  simp_rw [exp_tilt]
  rw [← div_div]
  simp only [FiniteLaw.expect,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma expect_inside (P : FiniteLaw α) {f : α → ℝ} (h : ∀ a, |f a| < 1) :
    |P.expect f| < 1 := by
  have hh := P.expect_pos (f := fun a => 1 - f a)
    (fun a => sub_pos.mpr (abs_lt.mp (h a)).2)
  have hl := P.expect_pos (f := fun a => f a - (-1))
    (fun a => sub_pos.mpr (abs_lt.mp (h a)).1)
  rw [P.expect_sub,P.expect_const] at hh hl
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma gram_mean {X Y : Type*} {K : X → X → ℝ} (h : Represented K)
    {A : Y → Type} [∀ y, Fintype (A y)] (P : (y : Y) → FiniteLaw (A y))
    (f : (y : Y) → A y → X) :
    Represented (fun y z => (P y).expect (fun a => (P z).expect (fun b => K (f y a) (f z b)))) := by
  obtain ⟨I,φ,hφ⟩ := h
  refine ⟨I, fun y i => (P y).expect (fun a => φ (f y a) i),?_⟩
  intro y z
  simp only [FiniteLaw.expect,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro j _
  refine (((hφ (f y i) (f z j)).mul_left ((P z).weight j)).mul_left
    ((P y).weight i)).congr_fun ?_
  intro k
  ring

lemma gram_diag {X : Type*} {K : X → X → ℝ} (h : Represented K) (x y : X) :
    0 ≤ K x x + K y y - K x y - K y x := by
  obtain ⟨I,φ,hφ⟩ := h
  have ht := (((hφ x x).add (hφ y y)).sub (hφ x y)).sub (hφ y x)
  rw [← ht.tsum_eq]
  exact tsum_nonneg fun i => by nlinarith [sq_nonneg (φ x i-φ y i)]

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
