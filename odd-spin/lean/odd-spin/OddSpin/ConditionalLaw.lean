module
public import OddSpin.UniformSeparation

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Conditional symmetry only almost surely
We work with the input function itself. Replacing the exceptional
roots by one symmetric root preserves the outer law on every
independent copy, including all random degrees in the site term. -/
variable {m a : ℝ} {X : Literal.Mark}

def ConditionallySymmetric (X : Literal.Mark) :=
  ∀ᵐ w : U, ∀ g : ℝ → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |x| ≤ 1 → |g x| ≤ C) →
    (∫ s, g (X.spin w s)) = ∫ s, g (-X.spin w s)

def keepSign : Tilt U U where
  bias _ _ := 1
  bound _ _ := by norm_num
  meas := measurable_const

def Mark.rekey (X : Literal.Mark) (r : U → U) (hr : Measurable r) : Literal.Mark where
  spin u := X.spin (r u)
  measurable := X.measurable.comp ((hr.comp measurable_fst).prodMk measurable_snd)
  bound _ _ := X.bound _ _

def Samples.pure (X : Literal.Mark) (r : U → U) (hr : MeasurePreserving r) :
    Samples (X.rekey r hr.measurable).base X.base keepSign where
  root := r
  law_root := hr
  law_leaf w g _ _ := by
    apply integral_congr_ae
    filter_upwards with s
    change g (X.spin (r w) s) =
      mix 1 (g (X.spin (r w) s)) (g (-X.spin (r w) s))
    unfold mix; ring

lemma conditional_draw (h : ConditionallySymmetric X) :
    ∃ r : U → U, ∃ hr : MeasurePreserving r,
      Nonempty (Samples (X.rekey r hr.measurable).base X.base 0) := by
  classical
  unfold ConditionallySymmetric at h
  obtain ⟨w₀,h₀⟩ := h.exists
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let r (w : U) := if w ∈ N then w₀ else w
  have hr : MeasurePreserving r := by
    refine (MeasurePreserving.id volume).congr (Measurable.ite hm measurable_const measurable_id) ?_
    exact ae_iff.mpr (measure_mono_null (fun w hw => by
      by_contra h'; exact hw (ite_eq_right h').symm) hn)
  have he (w : U) : ∀ g : ℝ → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |x| ≤ 1 → |g x| ≤ C) →
      (∫ s, g (X.spin (r w) s)) = ∫ s, g (-X.spin (r w) s) := by
    unfold r
    split
    · exact h₀
    next hw => exact by_contra (fun he' => hw (hN he'))
  refine ⟨r,hr,⟨r,hr,?_⟩⟩
  rintro w g hg ⟨C,hC⟩
  have hp : Measurable (X.spin (r w)) := X.measurable.comp measurable_prodMk_left
  have h₁ : Integrable (fun s => g (X.spin (r w) s)) volume :=
    int_bdd (hg.comp hp) fun s => hC _ (X.bound _ s)
  have h₂ : Integrable (fun s => g (-X.spin (r w) s)) volume :=
    int_bdd (hg.comp hp.neg) fun s => hC _ (by simpa using X.bound (r w) s)
  change (∫ s, g (X.spin (r w) s)) =
    ∫ s, mix 0 (g (X.spin (r w) s)) (g (-X.spin (r w) s))
  simp only [mix,add_zero,sub_zero,one_mul,integral_div]
  rw [integral_add h₁ h₂,he w g hg ⟨C,hC⟩]
  ring

theorem conditional_cost (hs : ConditionallySymmetric X) (h : OneStep.Small a m)
    (p : ℕ) (b : ℝ) :
    J (X.one ⟨h.interior,h.below⟩) p b a = OneStep.J X.base 0 p b a m := by
  obtain ⟨r,hr,⟨R⟩⟩ := conditional_draw hs
  exact ((Samples.pure X id (MeasurePreserving.id volume)).cost h p b).trans
    (((Samples.pure X r hr).cost h p b).symm.trans (R.cost h p b))


end
end OddSpin.Literal
