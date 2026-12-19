module

public import OddSpin.GramMargin
public import OddSpin.Mechanism

@[expose] public section
open MeasureTheory Filter Topology

namespace OddSpin.OneStep
noncomputable section

/-!
# Passing from the exact one-step phase to a witness

Only conditional moments of orders 2 through 10 are needed. Control
of the mean of each moment would not imply control of the root event:
we use the second moments over the quenched root.
-/

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

structure Converges (X : ℝ → Base Ω S) (m : ℝ → ℝ) (m₀ v : ℝ) : Prop where
  interior : m₀ ∈ Set.Ioo (0:ℝ) 1
  positive : 0 < v
  exponent : Tendsto m (𝓝[>] 0) (𝓝 m₀)
  moments : ∀ j ∈ Set.Icc 1 5, Tendsto
    (fun a => error (X a) (gaussianMoment m₀ v) j) (𝓝[>] (0:ℝ)) (𝓝 0)

variable {p : ℕ} {b m₀ v : ℝ} {X : ℝ → Base Ω S} {m : ℝ → ℝ}

theorem Converges.gram (h : Converges X m m₀ v) :
    ∃ κ > (0:ℝ), Tendsto (fun a => (X a).outer.real (good (X a) κ)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  obtain ⟨κ,hκ,hs⟩ := exists_strong (gaussian_form_pos h.interior.2.le h.positive)
  exact ⟨κ,hκ,most_good hκ hs h.moments⟩

theorem Converges.uniform (h : Converges X m m₀ v) :
    ∃ η > (0:ℝ), ∃ κ > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      η ≤ m a ∧ m a ≤ 1-η ∧ η ≤ (X a).outer.real (good (X a) κ) := by
  obtain ⟨κ,hκ,ht⟩ := h.gram
  let η := min (m₀/2) ((1-m₀)/2)
  obtain ⟨hl,hu⟩ := h.interior
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have h₀ : η < m₀ := (min_le_left _ _).trans_lt (by linarith)
  have h₁ : m₀ < 1-η := by unfold η; linarith [min_le_right (m₀/2) ((1-m₀)/2)]
  refine ⟨η,hη,κ,hκ,?_⟩
  filter_upwards [h.exponent.eventually (lt_mem_nhds h₀),
    h.exponent.eventually (gt_mem_nhds h₁),ht.eventually (lt_mem_nhds (h₀.trans hu))]
    with a ha hb hc
  exact ⟨ha.le,hb.le,hc.le⟩

/-- The conclusion retains the leading power, as well as strictness. -/
theorem gaussian_witness (hp : Odd p) (hp₃ : 3 ≤ p) (hb : 0 < b)
    (h : Converges X m m₀ v) :
    ∃ cs > (0:ℝ), ∃ ce > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
    m a ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ t : Tilt Ω S,
      J (X a) t p b a (m a) ≤ J (X a) 0 p b a (m a) -
        cs * a^((12:ℝ)-8/p) + ce * a^12 ∧
      J (X a) t p b a (m a) < J (X a) 0 p b a (m a) := by
  obtain ⟨η,hη,κ,hκ,hm⟩ := h.uniform
  obtain ⟨cs,hcs,ce,hce,hsep⟩ := separation (Ω := Ω) (S := S) hp hp₃ hb hη hκ
  refine ⟨cs,hcs,ce,hce,?_⟩
  filter_upwards [hm, hsep] with a ha hs
  obtain ⟨t,_,ht⟩ := hs (m a) ha.1 ha.2.1 (X a) ha.2.2
  exact ⟨⟨hη.trans_le ha.1,by linarith [ha.2.1]⟩,t,ht⟩

end
end OddSpin.OneStep
