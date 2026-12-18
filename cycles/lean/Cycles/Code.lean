module
public import Cycles.Uniform

@[expose] public section
namespace Cycles
noncomputable section
open MeasureTheory Filter Real Finset
open scoped Classical ENNReal

/-- Measurability for a finite-valued observation, stated without imposing
a measurable-space instance on its codomain. -/
def Code {Ω A : Type} [MeasurableSpace Ω] (f : Ω → A) :=
  ∀ a, MeasurableSet {w | f w = a}

theorem ms_const {Ω : Type} [MeasurableSpace Ω] (P : Prop) : MeasurableSet {_w : Ω | P} := by
  by_cases h : P <;> simp [h]

theorem ms_all {Ω A : Type} [MeasurableSpace Ω] [Countable A] {P : Ω → A → Prop}
    (h : ∀ a, MeasurableSet {w | P w a}) : MeasurableSet {w | ∀ a, P w a} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

namespace Code
variable {Ω Δ A B : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {f : Ω → A}

theorem comp (h : Code f) {g : Δ → Ω} (hg : Measurable g) : Code (fun w => f (g w)) :=
  fun a => hg (h a)

theorem pair (h : Code f) {g : Ω → B} (hg : Code g) : Code (fun w => (f w,g w)) := by
  rintro ⟨x,y⟩
  simp only [Prod.mk.injEq]
  exact (h x).inter (hg y)

theorem pi [Countable B] {g : Ω → B → A} (h : ∀ b, Code (fun w => g w b)) : Code g := by
  intro y
  simp only [funext_iff]
  exact ms_all fun b => h b (y b)

theorem order [PartialOrder A] [Countable A] (h : ∀ a, MeasurableSet {w | a ≤ f w}) :
    Code f := by
  intro a
  have he : {w | f w = a} = {w | ∀ b, b ≤ f w ↔ b ≤ a} := by
    ext w; exact ⟨fun e b => by rw [show f w = a from e],fun hh => eq_of_forall_le_iff hh⟩
  rw [he]
  exact ms_all fun b => (h b).iff (ms_const _)

variable [Fintype A]

theorem meas [MeasurableSpace B] (h : Code f) (g : A → B) :
    Measurable (fun w => g (f w)) := by
  intro s _
  have he : (fun w => g (f w)) ⁻¹' s = ⋃ a, {w | f w = a} ∩ { w : Ω | g a ∈ s} := by
    ext w
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    exact ⟨fun e => ⟨_,rfl,e⟩,fun ⟨_,e,h'⟩ => e.symm ▸ h'⟩
  rw [he]
  exact MeasurableSet.iUnion fun a => (h a).inter (ms_const _)

theorem bind (h : Code f) (g : A → B) : Code (fun w => g (f w)) := by
  let _ : MeasurableSpace B := ⊤
  exact fun b => h.meas g (show MeasurableSet ({b}:Set B) from trivial)

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem integrable (h : Code f) (g : A → ℝ) :
    Integrable (fun w => g (f w)) μ := by
  refine Integrable.of_bound (h.meas g).aestronglyMeasurable (∑ a, ‖g a‖) ?_
  exact Eventually.of_forall fun w => single_le_sum (f := fun i => ‖g i‖)
    (fun i _ => norm_nonneg _) (mem_univ (f w))

theorem sum (h : Code f) (g : A → ℝ) :
    ∫ w, g (f w) ∂μ = ∑ a, μ.real {w | f w = a} * g a := by
  let t (a : A) := {w | f w = a}
  have he (w : Ω) : g (f w) = ∑ a, (t a).indicator (fun _ => g a) w := by
    simp [t,Set.indicator]
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => (integrable_const (g a)).indicator (h a))]
  exact sum_congr rfl fun a _ => by rw [integral_indicator (h a),setIntegral_const,smul_eq_mul]

variable [IsProbabilityMeasure μ]
def law (h : Code f) : Dist A :=
  ⟨fun a => μ.real {w | f w = a},fun _ => measureReal_nonneg,by
    simpa using (h.sum μ (fun _ => 1)).symm⟩

theorem expect (h : Code f) (g : A → ℝ) :
    (h.law μ).E g = ∫ w, g (f w) ∂μ := (h.sum μ g).symm

theorem iid {I : Type} [Fintype I] [DecidableEq I] (h : Code f) (g : (I → A) → ℝ) :
    ∫ u, g (f ∘ u) ∂Measure.pi (fun _ : I => μ) = ((h.law μ).iid I).E g := by
  have hp : Code (fun u : I → Ω => f ∘ u) := Code.pi (fun i => h.comp (measurable_pi_apply i))
  rw [hp.sum _ g]
  apply sum_congr rfl
  intro v _
  have he : {u : I → Ω | f ∘ u = v} = Set.univ.pi (fun i => {x | f x = v i}) := by
    ext u; simp [funext_iff]
  rw [he,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

end Code
end
end Cycles
