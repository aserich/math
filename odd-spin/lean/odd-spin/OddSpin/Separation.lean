module
public import OddSpin.BothMinima
public import OddSpin.MeshResponse

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Statement
noncomputable section
open OddSpin.Moment OddSpin.Physical OddSpin.Layer OddSpin.Tree OddSpin.Literal

/-! # Corollary 1.1 on the original finite meshes

This form spells out the infimum over the actual finite tuples of
seeds. The competitor has one interior level, on the same mesh as a
symmetric minimizing fixed point. The arity and its two arithmetic
conditions are the only inputs.
-/

theorem corollary_one_one (p : ℕ) (hp : Odd p) (h₃ : 3 ≤ p) :
    ∃ b > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      a ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < b^2/a^2 ∧ 0 < Real.artanh a ∧
      ∃ (f m : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (X Y : Literal.Mark) (x : Box forest),
        Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 f) ∧
        Symmetric X ∧ HasOneStepLaw x m X ∧ LeastFixed (p-1) (p*b^2) a x ∧
        Literal.J (X.one hm) p b a = f ∧
        IsLeast (fixedValues p b a) f ∧
        IsLeast (allValues p b a) (⨅ Z : FiniteTrial, Literal.J Z.trial p b a) ∧
        (⨅ Z : FiniteTrial, Literal.J Z.trial p b a) ≤ Literal.J (Y.one hm) p b a ∧
        Literal.J (Y.one hm) p b a < f := by
  obtain ⟨b,_,_,m,X,h⟩ := exact_one_step p h₃
  obtain ⟨_,_,_,_,hw⟩ := h.gap hp h₃
  refine ⟨b,h.strength,?_⟩
  filter_upwards [h.exact,hw,tiny_eventually] with a hX hY ha
  obtain ⟨hm,x,hs,hlaw,hx,_,ht⟩ := hX
  obtain ⟨_,Y,_,hlo,hlt⟩ := hY
  obtain ⟨f,hf,hmin⟩ := pressure_is_least p (by omega) h.strength ha
  obtain rfl := tendsto_nhds_unique ht hf
  have ha' := ha.1
  have hb := h.strength
  refine ⟨ha.open,by positivity,Real.artanh_pos ha.open,_,m a,hm,X a,Y,x,
    ht,hs,hlaw,hx,rfl,hmin,?_⟩
  rw [←unrestricted_finite]
  exact ⟨unrestricted_is_least _ (by omega) _ ha,hlo,hlt⟩

end
end OddSpin.Statement

