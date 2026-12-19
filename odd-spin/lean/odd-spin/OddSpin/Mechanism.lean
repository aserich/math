module

public import OddSpin.PoissonLoss

@[expose] public section
open MeasureTheory Filter Topology

namespace OddSpin.OneStep
noncomputable section

/-!
# Theorem 2, uniformly for η ≤ m ≤ 1-η

The quenched coupling sign already multiplies the product of the
biases in every group. We can consequently orient every tilt the same
way at its root. The rigorous comparison uses the two distributions
themselves. No site, edge or moment bound is an input.
-/

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable {p : ℕ} {b m a η κ u : ℝ}

lemma scaled_cost {S₀ S₁ E₀ E₁ c : ℝ} (hp : 1 ≤ p) (ha : 0 < a)
    (hη : 0 < η) (hm : η ≤ m) (hm' : m ≤ 1)
    (hc : 0 ≤ c) (hs : c ≤ S₀ - S₁) (he : E₀-E₁ ≤ 32*a^14) :
    (S₁ - b^2/a^2 * ((p:ℝ)-1) * E₁)/m ≤
      (S₀ - b^2/a^2 * ((p:ℝ)-1) * E₀)/m - c + edgeConstant p b η * a^12 := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hm₀ := hη.trans_le hm
  have hh : b^2/a^2*((p:ℝ)-1)*(E₀-E₁) ≤ edgeConstant p b η * a^12 * m := by
    calc
      _ ≤ b^2/a^2*((p:ℝ)-1)*(32*a^14) := by gcongr
      _ = edgeConstant p b η * a^12 * η := by unfold edgeConstant; field_simp
      _ ≤ _ := by unfold edgeConstant; gcongr
  rw [div_le_iff₀ hm₀, add_mul, sub_mul, div_mul_cancel₀ _ hm₀.ne']
  linarith [mul_le_of_le_one_right hc hm']

lemma estimate (X : Base Ω S) (t : Tilt Ω S) (hp : Odd p) (hp₃ : 3 ≤ p)
    (h : Small a m) (hab : a ≤ b/3) (hu : 0 < u) (hu' : u ≤ 1)
    (hη : 0 < η) (hm : η ≤ m) (hm' : m ≤ 1-η)
    (hsmall : 2*1546 * a^((2:ℝ)/p) ≤ lead p η u)
    (ht : Targeted X t κ (target p m u a))
    (hgood : η ≤ X.outer.real (good X κ)) :
    J X t p b a m ≤ J X 0 p b a m - siteConstant p η u * a^((12:ℝ)-8/p) +
      edgeConstant p b η * a^12 := by
  unfold J
  rw [grouped_zero (by omega : 0 < p-1), grouped_zero hp.pos]
  exact scaled_cost hp.pos h.pos hη hm h.below.le
    (mul_nonneg (siteConstant_pos _ hη hu).le (Real.rpow_nonneg h.pos.le _))
    (site_loss X t hp.pos h hab hu hu' hη hm hm' hsmall ht hgood)
    (edge_cost X t hp h ht)

lemma small_parameters (hp : 3 ≤ p) (hb : 0 < b) (hη : 0 < η) (hu : 0 < u) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ 1/8 ∧ a ≤ b/3 ∧
      2*1546 * a^((2:ℝ)/p) ≤ lead p η u ∧
      edgeConstant p b η * a^12 < siteConstant p η u * a^((12:ℝ)-8/p) := by
  have hp₀ : 0 < p := by omega
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/8)).filter_mono nhdsWithin_le_nhds,
    (eventually_le_nhds (by positivity : (0:ℝ) < b/3)).filter_mono nhdsWithin_le_nhds,
    Twist.small_power (by positivity : 0 < (2:ℝ)/p) (lead_pos hη hu p) (2*1546),
    Twist.small_power (by positivity : 0 < (8:ℝ)/p) (siteConstant_pos p hη hu)
      (edgeConstant p b η)] with a ha ha' hab hs hd
  exact ⟨ha, ha', hab, hs.le, Twist.powers_separate ha hd⟩

/-- Full comparison for measurable one-step trials. The constants
and the smallness neighbourhood precede m, the trial, and its seeds. -/
theorem separation (hp : Odd p) (hp₃ : 3 ≤ p) (hb : 0 < b)
    (hη : 0 < η) (hκ : 0 < κ) :
    ∃ cs > (0:ℝ), ∃ ce > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ (m : ℝ), η ≤ m → m ≤ 1-η → ∀ X : Base Ω S,
      η ≤ X.outer.real (good X κ) →
      ∃ t : Tilt Ω S, Targeted X t κ (target p m (amplitude κ) a) ∧
        J X t p b a m ≤ J X 0 p b a m - cs * a^((12:ℝ)-8/p) + ce * a^12 ∧
        J X t p b a m < J X 0 p b a m := by
  have hu := amp_pos hκ
  have he : 0 < edgeConstant p b η := by
    have h : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
    unfold edgeConstant
    positivity
  refine ⟨_, siteConstant_pos p hη hu, _, he, ?_⟩
  filter_upwards [small_parameters hp₃ hb hη hu] with a h
  obtain ⟨ha,ha',hab,hs,hd⟩ := h
  intro m hm hm' X hgood
  have hr : Small a m := ⟨ha,ha',hη.trans_le hm,by linarith⟩
  obtain ⟨t,ht⟩ := choose_tilt X p hκ hr.interior hr.below ha hr.le_one
  have hJ := estimate X t hp hp₃ hr hab hu (amp_le _) hη hm hm' hs ht hgood
  exact ⟨t,ht,hJ,by linarith⟩

end
end OddSpin.OneStep
