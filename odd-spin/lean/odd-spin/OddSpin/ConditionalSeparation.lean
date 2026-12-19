module
public import OddSpin.ConditionalLaw

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # The uniform tilt with a specified input mark
The two constants and the right-hand neighbourhood are chosen
before the exponent, the mark, and its good roots. In particular
the lower endpoint of the allowed interval can be arbitrarily
far below 1/2. -/

variable {p : ℕ} {a b m η κ : ℝ}

/-- Theorem 2 for arbitrary input functions of two uniforms. -/
theorem conditional_separation (hp : Odd p) (h₃ : 3 ≤ p) (hb : 0 < b)
    (hη : 0 < η) (hκ : 0 < κ) :
    ∃ cs > (0:ℝ), ∃ ce > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ (m : ℝ) (hm : m ∈ Ioo (0:ℝ) 1), η ≤ m → m ≤ 1-η →
      ∀ X : Literal.Mark, ConditionallySymmetric X →
      η ≤ volume.real (good X.base κ) →
      ∃ Y : Literal.Mark,
        J (Y.one hm) p b a ≤ J (X.one hm) p b a - cs*a^((12:ℝ)-8/p) + ce*a^12 ∧
        unrestricted p b a ≤ J (Y.one hm) p b a ∧
        J (Y.one hm) p b a < J (X.one hm) p b a := by
  obtain ⟨cs,hcs,ce,hce,ht⟩ := OneStep.separation (Ω:=U) (S:=U) hp h₃ hb hη hκ
  refine ⟨cs,hcs,ce,hce,?_⟩
  filter_upwards [ht,tiny_eventually] with a ht' ha
  intro m hm hm₁ hm₂ X hs hg
  have hh : OneStep.Small a m := ⟨ha.1,ha.small.2.le,hm.1,hm.2⟩
  obtain ⟨t,_,ht₁,ht₂⟩ := ht' m hm₁ hm₂ X.base hg
  obtain ⟨Y,⟨R⟩⟩ := sampleFrom X.base t rfl id (MeasurePreserving.id volume)
  refine ⟨Y,?_,ciInf_le (lower_bound (by omega : 1 ≤ p) b hh) _,?_⟩
  · rw [R.cost hh,conditional_cost hs hh]
    exact ht₁
  rw [R.cost hh,conditional_cost hs hh]
  exact ht₂


end
end OddSpin.Literal
