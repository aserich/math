-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Tangent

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

open Batch Counts

variable {A α β : Type} [Fintype α] [Fintype β]

def response (d : ℝ≥0) (P : FiniteLaw α) (f : α → A) (G : List A → ℝ) (a : A) :=
  site d P f (fun xs => G (a::xs) - G xs)

lemma samp_expected (P : FiniteLaw α) (Q : FiniteLaw β) (k : ℕ) (H : List α → β → ℝ) :
    sampling P k (fun xs => Q.expect (H xs)) =
      Q.expect (fun b => sampling P k (fun xs => H xs b)) := by
  simp_rw [sampling_pi]
  exact FiniteLaw.expect_comm _ _ (fun x => H (List.ofFn x))

lemma site_marg (d : ℝ≥0) (P : FiniteLaw α) (f : α → A) (Q : FiniteLaw β)
    (g : β → A) {G : List A → ℝ} {B : ℝ} (hg : Lips G B) :
    site d P f (marg G Q g) = Q.expect (fun b => response d P f G (g b)) := by
  unfold site marg
  let H := fun xs : List α => fun b => G (g b :: xs.map f) - G (xs.map f)
  let W := fun k b => sampling P k (fun xs => H xs b)
  have he (k) := samp_expected P Q k H
  change (∫ k, sampling P k (fun xs => Q.expect (H xs)) ∂poissonMeasure d) = _
  simp_rw [he]
  exact FiniteLaw.integral_expect_bounded Q (poissonMeasure d) W
    (fun _ => measurable_of_countable _) (B := B) (fun k b => samp_bound P k fun _ _ => hg _ _)

lemma int_marg (d : ℝ≥0) (P : FiniteLaw α) (f : α → A) (Q : FiniteLaw β)
    (g : β → A) {G : List A → ℝ} {B : ℝ} (hg : Lips G B) :
    Integrable (fun k => sampling P k (fun z => marg G Q g (z.map f))) (poissonMeasure d) :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
    (ae_of_all _ fun k => by rw [Real.norm_eq_abs]
                             exact samp_bound _ _ fun _ _ => FiniteLaw.abs_expect_le _ fun _ => hg _ _)

theorem site_tangent (P : FiniteLaw α) (f : α → A) (Q : FiniteLaw β) (g : β → A)
    {G : List A → ℝ} {B : ℝ} (h : Regular G B) (hg : Represented (defect G))
    {d : ℝ≥0} (hd : 0 < d) :
    site d Q g G - site d P f G ≤ (d:ℝ) * (Q.expect (fun b => response d P f G (g b)) -
      P.expect (fun a => response d P f G (f a))) := by
  refine (tangent P f Q g h hg hd).trans (le_of_eq ?_)
  rw [← site_marg _ _ _ _ _ h.cost,← site_marg _ _ _ _ _ h.cost]
  unfold site grad randomLength
  simp_rw [samp_sub]
  rw [integral_sub (int_marg d P f Q g h.cost) (int_marg d P f P f h.cost)]

theorem supported_plane (P : FiniteLaw α) (f : α → A) (Q : FiniteLaw β) (g : β → A)
    {G : List A → ℝ} {B : ℝ} (h : Regular G B) (hg : Represented (defect G))
    {d : ℝ≥0} (hd : 0 < d) (c : A → ℝ) {ε : ℝ}
    (hc : ∀ a, |response d P f G a - c a| ≤ ε) :
    site d Q g G - (d:ℝ)*Q.expect (fun b => c (g b)) ≤
      site d P f G - (d:ℝ)*P.expect (fun a => c (f a)) + 2*(d:ℝ)*ε := by
  have he {ι : Type} [Fintype ι] (R : FiniteLaw ι) (u : ι → A) :
      |R.expect (fun i => response d P f G (u i))-R.expect (fun i => c (u i))| ≤ ε := by
    rw [← R.expect_sub]; exact FiniteLaw.abs_expect_le _ fun _ => hc _
  linarith only [site_tangent P f Q g h hg hd,
     mul_le_mul_of_nonneg_left (abs_le.mp (he Q g)).2 d.coe_nonneg,
     mul_le_mul_of_nonneg_left (abs_le.mp (he P f)).1 d.coe_nonneg]

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
