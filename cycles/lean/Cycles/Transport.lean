module
public import Cycles.Network
public import Cycles.Policy

@[expose] public section
namespace Cycles
noncomputable section
open MeasureTheory Filter Finset Labels
open scoped Classical

variable {I J : Type}

def Agree (R : I → J → Prop) (w : Sample I) (z : Sample J) :=
  ∀ ⦃i j⦄, R i j → z.1 j = w.1 i ∧ z.2 j = w.2 i

namespace Match
variable {S : Finset I} {T : Finset J} {R : I → J → Prop}

def pull (m : Match S T R) (t : J → ℝ) (i : I) :=
  if hi : i ∈ S then t (m.equiv ⟨i,hi⟩) else 0

theorem pull_at (m : Match S T R) (t : J → ℝ) {i j} (e : R i j) :
    m.pull t i = t j := by
  rw [pull,dite_eq_left (m.src e)]
  exact congrArg t (m.uniq (m.rel_equiv _) e)

theorem pull_meas (m : Match S T R) : Measurable m.pull := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ S
  · simp only [pull,dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [pull,dite_eq_right h]
    exact measurable_const

def back (m : Match S T R) (z : Sample J) : Sample I := (m.pull z.1,m.pull z.2)

theorem back_meas (m : Match S T R) : Measurable m.back :=
  (m.pull_meas.comp measurable_fst).prodMk (m.pull_meas.comp measurable_snd)

theorem back_agree (m : Match S T R) (z : Sample J) : Agree R (m.back z) z :=
  fun _ _ h => ⟨(m.pull_at _ h).symm,(m.pull_at _ h).symm⟩

theorem pull_ext (m : Match S T R) {t u v : J → ℝ} {i : I} {j : J}
    (hij : R i j) (h : ∀ a, t a < t j → u a = v a) :
    ∀ a, m.pull t a < m.pull t i → m.pull u a = m.pull v a := by
  intro a ha
  by_cases hin : a ∈ S
  · obtain ⟨b,hb⟩ := m.fwd a hin
    rw [m.pull_at _ hb,m.pull_at _ hij] at ha
    rw [m.pull_at _ hb,m.pull_at _ hb,h b ha]
  · simp only [pull,dite_eq_right hin]

end Match

variable [Fintype I] [Fintype J]

def subLabels (e : J → I) (w : Sample I) : Sample J := (w.1 ∘ e,w.2 ∘ e)

theorem subLabels_law (e : J → I) (h : Function.Injective e) :
    MeasurePreserving (subLabels e) (labels I) (labels J) :=
  (subcube e h).prod (subcube e h)

theorem subLabels_integral (e : J → I) (h : Function.Injective e)
    (f : Sample J → ℝ) (hf : Measurable f) :
    ∫ w, f (subLabels e w) ∂labels I = ∫ z, f z ∂labels J := by
  have hm := subLabels_law e h
  exact (integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [hm.map_eq])

/-- A local observable has the same integral under isomorphic labelled regions.
Only the restriction of the product measure is used. -/
theorem Match.integral {S : Finset I} {T : Finset J} {R : I → J → Prop}
    (m : Match S T R) (f : Sample I → ℝ) (g : Sample J → ℝ)
    (hf : Measurable f) (h : ∀ w z, Agree R w z → f w = g z) :
    ∫ w, f w ∂labels I = ∫ z, g z ∂labels J := by
  let e : ↥S → J := fun i => (m.equiv i).val
  have he : Function.Injective e := Subtype.val_injective.comp m.equiv.injective
  let fill := fun w : Sample ↥S =>
    ((fun i : I => if hi : i ∈ S then w.1 ⟨i,hi⟩ else 0),
      (fun i : I => if hi : i ∈ S then w.2 ⟨i,hi⟩ else 0))
  have hm : Measurable fill := by
    apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i <;> by_cases hi : i ∈ S
    · simp only [dite_eq_left hi]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [dite_eq_right hi]; exact measurable_const
    · simp only [dite_eq_left hi]; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [dite_eq_right hi]; exact measurable_const
  have left (w : Sample I) : f (fill (subLabels (Subtype.val : ↥S → I) w)) = f w := by
    rw [h w (m.symm.back w) (fun _ _ e => by
      exact ⟨m.symm.pull_at _ e,m.symm.pull_at _ e⟩)]
    apply h
    intro i j hij
    simp only [fill,subLabels,Match.back,Function.comp_apply,dite_eq_left (m.src hij)]
    exact ⟨m.symm.pull_at _ hij,m.symm.pull_at _ hij⟩
  have right (z : Sample J) : f (fill (subLabels e z)) = g z := by
    apply h
    intro i j hij
    simp only [fill,subLabels,e,Function.comp_apply,dite_eq_left (m.src hij)]
    have ht := m.uniq hij (m.rel_equiv ⟨i,m.src hij⟩)
    exact ⟨congrArg _ ht,congrArg _ ht⟩
  have h1 := subLabels_integral (Subtype.val : ↥S → I) Subtype.val_injective
    (fun w => f (fill w)) (hf.comp hm)
  have h2 := subLabels_integral e he (fun w => f (fill w)) (hf.comp hm)
  simp_rw [left] at h1
  simp_rw [right] at h2
  exact h1.trans h2.symm
end
end Cycles
