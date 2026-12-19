module
public import OddSpin.UniformEvaluation
public import OddSpin.PhasePoint

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-!
## A quantitative witness on a single mesh with a single uniform at each level

The law at the root is z, with its individual child laws symmetrized.
Conditional symmetry is made explicit by testing against every bounded
measurable function. To compare the original and the perturbed costs
we may use the same root sampler but do not need to couple the two trials.
-/
variable {p : ℕ} {a b m η κ v m₀ : ℝ}

def Symmetric (Y : Literal.Mark) :=
  ∀ (u : U) (g : ℝ → ℝ), Measurable g → (∃ C : ℝ, ∀ x, |x| ≤ 1 → |g x| ≤ C) →
    (∫ s, g (Y.spin u s)) = ∫ s, g (-Y.spin u s)

lemma Samples.symmetry {Y : Literal.Mark} {z : Directing}
    (R : Samples Y.base (Tree.generate z) 0) : Symmetric Y := by
  rintro u g hg ⟨C,hC⟩
  have hh := R.law_leaf u (fun x => g (-x)) (by fun_prop)
    ⟨C,fun x hx => hC _ (by simpa using hx)⟩
  refine (R.law_leaf u g hg ⟨C,hC⟩).trans (Eq.trans ?_ hh.symm)
  apply integral_congr_ae
  filter_upwards with s
  simp only [Tilt.zero_bias,neg_neg,mix]
  ring

lemma realize (h : OneStep.Small a m) (z : Directing) (t : Tilt Child U) (p : ℕ) (b : ℝ) :
    ∃ Y : Literal.Mark, Nonempty (Samples Y.base (Tree.generate z) t) ∧
      J (Y.one ⟨h.interior,h.below⟩) p b a = OneStep.J (Tree.generate z) t p b a m := by
  obtain ⟨Y,⟨R⟩⟩ := sample z t
  exact ⟨Y,⟨R⟩,R.cost h p b⟩

lemma realize_symmetric (h : OneStep.Small a m) (z : Directing) (p : ℕ) (b : ℝ) :
    ∃ X : Literal.Mark, Symmetric X ∧
      J (X.one ⟨h.interior,h.below⟩) p b a = OneStep.J (Tree.generate z) 0 p b a m := by
  obtain ⟨X,⟨R⟩,hX⟩ := realize h z 0 p b
  exact ⟨X,R.symmetry,hX⟩

/-- Theorem 2 in the literal finite-mesh convention. The starting
trial is the conditionally symmetric version of any directing law z. -/
theorem one_step_tilt (hp : Odd p) (h₃ : 3 ≤ p) (hb : 0 < b)
    (hη : 0 < η) (hκ : 0 < κ) :
    ∃ cs > (0:ℝ), ∃ ce > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ (m : ℝ), η ≤ m → m ≤ 1-η → ∀ z : Directing,
      η ≤ z.toMeasure.real (good (Tree.generate z) κ) →
      ∃ (hm : m ∈ Ioo (0:ℝ) 1) (X Y : Literal.Mark),
        Symmetric X ∧ J (X.one hm) p b a = OneStep.J (Tree.generate z) 0 p b a m ∧
        J (Y.one hm) p b a ≤ J (X.one hm) p b a - cs*a^((12:ℝ)-8/p) + ce*a^12 ∧
        J (Y.one hm) p b a < J (X.one hm) p b a := by
  obtain ⟨cs,hcs,ce,hce,ht⟩ := OneStep.separation (Ω:=Child) (S:=U) hp h₃ hb hη hκ
  refine ⟨cs,hcs,ce,hce,?_⟩
  filter_upwards [ht,tiny_eventually] with a ht' ha
  intro m hm hm' z hg
  have h : OneStep.Small a m := ⟨ha.1,ha.small.2.le,hη.trans_le hm,by linarith⟩
  obtain ⟨t,_,ht₁,ht₂⟩ := ht' m hm hm' (Tree.generate z) hg
  obtain ⟨X,hx,hX⟩ := realize_symmetric h z p b
  obtain ⟨Y,_,hY⟩ := realize h z t p b
  refine ⟨⟨h.interior,h.below⟩,X,Y,hx,hX,?_⟩
  rw [hY,hX]
  exact ⟨ht₁,ht₂⟩

theorem phase_witness {m : ℝ → ℝ} {z : ℝ → Directing}
    (H : Phase p b m₀ v m z) (hp : Odd p) (h₃ : 3 ≤ p) :
    ∃ cs > (0:ℝ), ∃ ce > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∃ (hm : m a ∈ Ioo (0:ℝ) 1) (X Y : Literal.Mark),
        Symmetric X ∧
        Tendsto (Physical.normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 (J (X.one hm) p b a)) ∧
        J (Y.one hm) p b a ≤ J (X.one hm) p b a - cs*a^((12:ℝ)-8/p) + ce*a^12 ∧
        unrestricted p b a ≤ J (Y.one hm) p b a ∧ J (Y.one hm) p b a < J (X.one hm) p b a := by
  have hc : Converges (fun a => Tree.generate (z a)) m m₀ v :=
    ⟨H.interior,H.positive,H.exponent,fun j hj => H.moments j hj.1⟩
  obtain ⟨η,hη,κ,hκ,hg⟩ := hc.uniform
  obtain ⟨cs,hcs,ce,hce,ht⟩ := one_step_tilt hp h₃ H.strength hη hκ
  refine ⟨cs,hcs,ce,hce,?_⟩
  filter_upwards [H.exact,hg,ht,tiny_eventually] with a hf hg' ht' ha
  obtain ⟨hm,X,Y,hs,hX,hY,hlt⟩ := ht' (m a) hg'.1 hg'.2.1 (z a) hg'.2.2
  exact ⟨hm,X,Y,hs,hX.symm ▸ hf.2.2,hY,
    ciInf_le (lower_bound hp.pos b (small_fan ha hm)) _,hlt⟩

end
end OddSpin.Literal
