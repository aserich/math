module
public import OddSpin.CountShift
public import OddSpin.Separation

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Strictness for the positive-level, counting-normalized recursion

The first exponent can be required to be strictly positive. Both sides
are now in counting measure, without subtracting the hyperbolic-cosine
term. No Ruelle weights occur in this deterministic representation.
-/

open Real ProbabilityTheory OddSpin.Physical

theorem positive_identity {p : ℕ} (hp : 1 ≤ p) (b : ℝ) {a β : ℝ}
    (ha : Tiny a) (hβ : tanh β = a) :
    (⨅ X : PositiveTrial, X.functional p (b^2/a^2) β) =
      Physical.shift (b^2/a^2) β + Literal.unrestricted p b a := by
  let Q : FiniteTrial := ⟨[],by simp,fun _ => 0,measurable_const,fun _ => by simp⟩
  let _ : Nonempty PositiveTrial := ⟨promote Q 0⟩
  rw [unrestricted_positive hp b ha]
  let C := Physical.shift (b^2/a^2) β
  have hb := lower_bound hp b (small_fan ha (m:=1/2) (by constructor <;> norm_num))
  have hl : BddBelow (Set.range (fun X : PositiveTrial => Literal.J X.trial p b a)) :=
    hb.mono (by rintro _ ⟨x,rfl⟩;exact ⟨x.trial,rfl⟩)
  have ht : BddBelow (Set.range (fun X : PositiveTrial => X.functional p (b^2/a^2) β)) := by
    refine ⟨C + (⨅ X : PositiveTrial, Literal.J X.trial p b a), ?_⟩
    rintro _ ⟨x,rfl⟩
    dsimp only
    rw [x.functional_eq hp b ha hβ]
    exact add_le_add_right (ciInf_le hl x) C
  apply le_antisymm
  · rw [←sub_le_iff_le_add']
    refine le_ciInf fun X => ?_
    rw [sub_le_iff_le_add',←X.functional_eq hp b ha hβ]
    exact ciInf_le ht X
  · refine le_ciInf fun X => ?_
    rw [X.functional_eq hp b ha hβ]
    exact add_le_add_right (ciInf_le hl X) C

/-- The gap survives with the private root removed, strict positive
exponents and unnormalized spin counting. -/
theorem strict_counting_bound (p : ℕ) (hp : Odd p) (h₃ : 3 ≤ p) :
    ∃ b > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      a ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < b^2/a^2 ∧ 0 < artanh a ∧
      ∃ P : ℝ, Tendsto (counting p (b^2/a^2) (artanh a)) atTop (𝓝 P) ∧
        (⨅ X : PositiveTrial, X.functional p (b^2/a^2) (artanh a)) < P := by
  obtain ⟨b,hb,h⟩ := OddSpin.Statement.separation_of_minima p hp h₃
  refine ⟨b,hb,?_⟩
  filter_upwards [h,tiny_eventually] with a hs ha
  obtain ⟨hm,hd,hβ,f,hf,_,_,hgap⟩ := hs
  let C := Physical.shift (b^2/a^2) (artanh a)
  refine ⟨hm,hd,hβ,C+f,?_,?_⟩
  · have hh : Tendsto (fun N => C+normalized p (b^2/a^2) (artanh a) N) atTop (𝓝 (C+f)) :=
      tendsto_const_nhds.add hf
    simpa only [normalized,C,add_sub_cancel] using hh
  · rw [positive_identity (by omega) _ ha (Real.tanh_artanh (abs_lt.mp ha.abs))]
    exact add_lt_add_right hgap C

end
end OddSpin.Literal
