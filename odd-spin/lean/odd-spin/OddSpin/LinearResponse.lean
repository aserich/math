module
public import OddSpin.ResponsePath

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! Lemma 10.2. The integrated response estimate holds for every
bounded measurable test vector, hence on the entire real span. -/
open Moment Set
variable {x y w : Box forest} {a b c : ℝ}

theorem linear_response (hc : 0 ≤ c) (ha : Tiny a)
    (hx : x ∈ domain) (hy : y ∈ domain) (hw : Bdd w b) :
    |dot a (R c a y - R c a x) w -
      c*(∫ t in (0:ℝ)..1, leadingTerm (R c a (inter t x y)) (y-x) w)| ≤
        (c*73728*a)*size a (y-x)*size a w := by
  let F t := dot a (R c a (inter t x y)) w
  let g t := c * leadingTerm (R c a (inter t x y)) (y-x) w
  have hg : ContinuousOn g (Icc 0 1) := continuousOn_const.mul (chord_cont hc ha hx hy hw)
  have he : inter 0 x y = x := by ext; simp [inter]
  have he' : inter 1 x y = y := by ext; simp [inter]
  rw [dot_sub ha.open (mark hc ha hy).1 (mark hc ha hx).1 hw,
    ←intervalIntegral.integral_const_mul]
  change |(dot a (R c a y) w - dot a (R c a x) w) - ∫ t in (0:ℝ)..1, g t| ≤ _
  rw [←show F 1 = dot a (R c a y) w by unfold F;rw [he'],
    ←show F 0 = dot a (R c a x) w by unfold F;rw [he]]
  apply integrate_chords hg
  intro s t hs hst ht
  have hu := domain_mix hx hy (show s ∈ Icc (0:ℝ) 1 from ⟨hs,hst.trans ht⟩)
  have hv := domain_mix hx hy (show t ∈ Icc (0:ℝ) 1 from ⟨hs.trans hst,ht⟩)
  obtain ⟨v,hv',hb⟩ := closed_chord hc ha hu hv hw
  refine ⟨s+(t-s)*v,⟨by nlinarith [hv'.1],by nlinarith [hv'.2]⟩,?_⟩
  rw [dot_sub ha.open (mark hc ha hv).1 (mark hc ha hu).1 hw,subpath,
    subpath_form,subpath_size hst] at hb
  unfold g F
  rw [mul_left_comm (t-s) c]
  exact hb.trans_eq (by ring)

lemma span_bdd (hw : w ∈ Submodule.span ℝ domain) : ∃ b, Bdd w b := by
  induction hw using Submodule.span_induction with
  | mem z hz => exact ⟨1,hz.1⟩
  | zero => exact ⟨0,fun _ => measurable_zero,by simp⟩
  | add x y _ _ hu hv =>
    obtain ⟨s,hs⟩ := hu
    obtain ⟨t,ht⟩ := hv
    exact ⟨s+t,fun i => (hs.meas i).add (ht.meas i),
      fun i z => (abs_add_le _ _).trans (add_le_add (hs.bd i z) (ht.bd i z))⟩
  | smul r x _ hu =>
    obtain ⟨s,hs⟩ := hu
    refine ⟨|r| * s,fun i => (hs.meas i).const_mul _,?_⟩
    intro i z
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hs.bd i z) (abs_nonneg r)

theorem span_response (hc : 0 ≤ c) (ha : Tiny a)
    (hx : x ∈ domain) (hy : y ∈ domain) (hw : w ∈ Submodule.span ℝ domain) :
    |dot a (R c a y - R c a x) w -
      c*(∫ t in (0:ℝ)..1, leadingTerm (R c a (inter t x y)) (y-x) w)| ≤
        (c*73728*a)*size a (y-x)*size a w := by
  obtain ⟨_,h⟩ := span_bdd hw
  exact linear_response hc ha hx hy h

end
end OddSpin.Layer
