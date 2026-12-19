module
public import OddSpin.SampleMoments

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # A minimizing fixed point realized by a single measurable mark
The mark in the pressure identity is the very same mark as in
the conditional moments and in the cavity equation. -/
open Moment
variable {p : ℕ} {a b m₀ v : ℝ} {m : ℝ → ℝ} {z : ℝ → Directing}

structure ExactPhase (p : ℕ) (b m₀ v : ℝ) (m : ℝ → ℝ) (X : ℝ → Literal.Mark) : Prop where
  strength : 0 < b
  interior : m₀ ∈ Ioo (0:ℝ) 1
  positive : 0 < v
  exponent : Tendsto m (𝓝[>] 0) (𝓝 m₀)
  exact : ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ (hm : m a ∈ Ioo (0:ℝ) 1) (x : Box forest),
    Symmetric (X a) ∧ HasOneStepLaw x (m a) (X a) ∧
    LeastFixed (p-1) (p*b^2) a x ∧
    game (p-1) (p*b^2) a (S (p*b^2) a) x (x^(p-1)) = J ((X a).one hm) p b a ∧
    Tendsto (Physical.normalized p (b^2/a^2) (Real.artanh a)) atTop
      (𝓝 (J ((X a).one hm) p b a))
  moments : ∀ j, 1 ≤ j → Tendsto (fun a =>
    OneStep.error (X a).base (gaussianMoment m₀ v) j) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem realize_phase (hp : 2≤p) (H : Phase p b m₀ v m z) :
    ∃ X, ExactPhase p b m₀ v m X := by
  choose X hX using fun a => sample (z a) 0
  let R (a) := (hX a).some
  refine ⟨X,H.strength,H.interior,H.positive,H.exponent,?_,?_⟩
  · filter_upwards [H.exact,tiny_eventually] with a he ha
    obtain ⟨hm,hx,hf⟩ := he
    have hh := (R a).cost (small_fan ha hm) p b
    refine ⟨hm,symmetric (m a) (z a),(R a).symmetry,(R a).hasLaw hm.2.le,hx,?_,?_⟩
    · obtain _|k := p
      · omega
      rw [Nat.add_sub_cancel,hh]
      exact Layer.evaluate ha hm (by omega) rfl _
    rw [hh]
    exact hf
  intro j hj
  exact (H.moments j hj).congr' (Eventually.of_forall fun a =>
    ((R a).moment_error _ _).symm)

theorem ExactPhase.gap {X : ℝ → Literal.Mark}
    (H : ExactPhase p b m₀ v m X) (hp : Odd p) (h₃ : 3≤p) :
    ∃ cs > (0:ℝ), ∃ ce > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∃ (hm : m a ∈ Ioo (0:ℝ) 1) (Y : Literal.Mark),
      J (Y.one hm) p b a ≤ J ((X a).one hm) p b a - cs*a^((12:ℝ)-8/p) + ce*a^12 ∧
      unrestricted p b a ≤ J (Y.one hm) p b a ∧
      J (Y.one hm) p b a < J ((X a).one hm) p b a := by
  have hc : Converges (fun a => (X a).base) m m₀ v :=
    ⟨H.interior,H.positive,H.exponent,fun j hj => H.moments j hj.1⟩
  obtain ⟨η,hη,κ,hκ,hg⟩ := hc.uniform
  obtain ⟨cs,hcs,ce,hce,ht⟩ := conditional_separation hp h₃ H.strength hη hκ
  refine ⟨cs,hcs,ce,hce,?_⟩
  filter_upwards [H.exact,hg,ht] with a hf hg' ht'
  obtain ⟨hm,_,hs,_⟩ := hf
  exact ⟨hm,ht' (m a) hm hg'.1 hg'.2.1 (X a) (Eventually.of_forall hs) hg'.2.2⟩


end
end OddSpin.Literal
