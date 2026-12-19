module
public import Occupy.Collar

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

def secondLimit (r s d : ℕ) :=
  √(((r:ℝ)+s-1)/((r:ℝ)+s-d))

def margin (r s d : ℕ) (u : ℝ) :=
  1 - 4 * (leftCoeff r s d + u) * (rightCoeff r s + u)

def upperCost (r s d : ℕ) (u : ℝ) :=
  (1+u) * ((√(d:ℝ)+u)*((1/d+u)/√(margin r s d u))) + u

theorem Params.sizes (P : Params r s d) (sub : (d:ℝ) < critical r s) :
    (1:ℝ) < d ∧ (d:ℝ) < (r:ℝ)+s := by
  exact ⟨by exact_mod_cast P.hd2,sub.trans P.crit.2⟩

theorem margin_zero (P : Params r s d) (sub : (d:ℝ) < critical r s) :
    margin r s d 0 = ((r:ℝ)+s-d)/(d*((r:ℝ)+s-1)) := by
  obtain ⟨hd,hk⟩ := P.sizes sub
  have h := sub_pos.mpr (hd.trans hk)
  have := mid_pos P.hr P.hs
  have := P.hd
  simp only [margin,leftCoeff,rightCoeff,add_zero,tiltRate]
  field_simp
  ring

theorem margin_pos (P : Params r s d) (sub : (d:ℝ) < critical r s) :
    0 < margin r s d 0 := by
  obtain ⟨hd,hk⟩ := P.sizes sub
  rw [margin_zero P sub]
  exact div_pos (sub_pos.mpr hk) (mul_pos (by linarith) (sub_pos.mpr (hd.trans hk)))

theorem upper_zero (P : Params r s d) (sub : (d:ℝ) < critical r s) :
    upperCost r s d 0 = secondLimit r s d := by
  have h := margin_pos P sub
  obtain ⟨hd,hk⟩ := P.sizes sub
  have hu := sub_pos.mpr hk
  have hv := sub_pos.mpr (hd.trans hk)
  have := P.hd
  simp only [upperCost,add_zero,one_mul,secondLimit]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity), div_pow,sq_sqrt h.le,
      sq_sqrt (by positivity),margin_zero P sub]
  field_simp

theorem choose_cost (P : Params r s d) (sub : (d:ℝ) < critical r s)
    (hx : secondLimit r s d < x) :
    ∃ t, 0 < t ∧ t < 1 ∧ 0 < margin r s d t ∧ upperCost r s d t < x := by
  have h : Continuous (margin r s d) := by unfold margin; fun_prop
  have he := margin_pos P sub
  have g : ContinuousAt (upperCost r s d) 0 := by unfold upperCost; fun_prop (disch:=positivity)
  rw [← upper_zero P sub] at hx
  have h1 : ∀ᶠ u in 𝓝 (0:ℝ), u < 1 := gt_mem_nhds zero_lt_one
  have h2 : ∀ᶠ u in 𝓝 (0:ℝ), 0 < margin r s d u := h.continuousAt.eventually (lt_mem_nhds he)
  have h3 : ∀ᶠ u in 𝓝 (0:ℝ), upperCost r s d u < x := g.eventually (gt_mem_nhds hx)
  have hu : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  exact (hu.and
    ((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds)).exists

/-- Only the sign of the first centered overlap moment is required.
    The actual wiring law will give this sign as a sum of squares. -/
theorem sum_W_bound (P : Params r s d) (sub : (d:ℝ) < critical r s)
    (hx : secondLimit r s d < x) :
    ∀ᶠ A in large r s d, firstDiff A ≤ 0 → secondZ A < x := by
  obtain ⟨u,hu,hu',hma,hx'⟩ := choose_cost P sub hx
  obtain ⟨δ,hδ,h⟩ := center_bound P (lt_add_of_pos_right _ hu) (lt_add_of_pos_right _ hu)
    hma hu
  filter_upwards [h,collar_bound P sub hδ hu hu'] with X hX he hsign
  exact (he hsign).trans_lt ((add_le_add_left
    (mul_le_mul_of_nonneg_left hX (by positivity)) u).trans_lt hx')
end
end Occupy
