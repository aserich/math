module
public import OddSpin.MinimizerCost

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Statement
noncomputable section
open OddSpin.Layer OddSpin.Tree OddSpin.Physical OddSpin.Moment

/-! # The pressure, the stationary minimum and the strict gap

In this file p is the arity. The set on the right includes all stationary
values in the moment closure, with no one-step restriction, while the
infimum on the left allows all finite meshes and all measurable marks.
-/

/-- Diagonal values of the compact game on the cavity equation. -/
def fixedValues (p : ℕ) (b a : ℝ) : Set ℝ :=
  {j | ∃ x ∈ domain, Same (R (p*b^2) a (x^(p-1))) x ∧
    game (p-1) (p*b^2) a (S (p*b^2) a) x (x^(p-1)) = j}

theorem pressure_is_least (p : ℕ) (hp : 2 ≤ p) {b a : ℝ} (hb : 0 < b) (ha : Tiny a) :
    ∃ f : ℝ, Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 f) ∧
      IsLeast (fixedValues p b a) f := by
  obtain ⟨x,hx,hf⟩ := cavity_pressure p hp hb ha
  refine ⟨_,hf,⟨x,hx.1,hx.2.1,rfl⟩,?_⟩
  rintro _ ⟨y,hy,h,rfl⟩
  exact hx.2.2 _ hy h

/-- The fair-sign specialization of Theorem 1 and Corollary 1.1 at
one and the same value of the normalized, limiting graph pressure. -/
theorem fixed_point_separation (p : ℕ) (hp : Odd p) (h₃ : 3 ≤ p) :
    ∃ b > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      a ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < b^2/a^2 ∧ 0 < Real.artanh a ∧
      ∃ f : ℝ, Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 f) ∧
        IsLeast (fixedValues p b a) f ∧ Literal.unrestricted p b a < f := by
  obtain ⟨b,hb,h⟩ := strict_separation p hp h₃
  refine ⟨b,hb,?_⟩
  filter_upwards [h,tiny_eventually] with a hs ha
  obtain ⟨hd,hβ,f,hf,hgap⟩ := hs
  obtain ⟨f',hf',hl⟩ := pressure_is_least p (by omega) hb ha
  obtain rfl := tendsto_nhds_unique hf hf'
  exact ⟨ha.open,hd,hβ,f,hf,hl,hgap⟩

end
end OddSpin.Statement
