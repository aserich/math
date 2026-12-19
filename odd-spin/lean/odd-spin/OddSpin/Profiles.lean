module

public import OddSpin.PhaseProjection
public import OddSpin.PressureBridge

@[expose] public section
open MeasureTheory Filter Topology Set
namespace OddSpin.Moment
noncomputable section
open OneStep

/-! Sampling the block moments needs no estimate on the probability
of a particular labeled partition. Positivity suffices, including when
the neighborhoods in a depend on the number of paths. -/

variable {H : Space} {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {x : ℝ → Box H} {p : ℕ} {m₀ v c q C D b : ℝ}
  {m δ : ℝ → ℝ} {F : ℝ → Branches H} {R : ℝ → Box H → Box H}
  {f : ℝ → Box H → Replica.Tr → ℝ} {g : ℝ → Box H → Replica.Qu → ℝ}
  {X : ℝ → Base Ω S}

def Cylinder (X : Base Ω S) (u y : Box H) (m v r : ℝ) (j k : ℕ) : Prop :=
  ∃ E : Set (axis H (j*k-1)).Ω, (axis H (j*k-1)).law E ≠ 0 ∧
    (∀ᵐ w ∂(axis H (j*k-1)).law.restrict E,
      u (j*k-1) w = block X j k) ∧
    (∀ᵐ w ∂(axis H (j*k-1)).law.restrict E,
      |y (j*k-1) w - gaussianMoment m v j ^ k| ≤ r)

theorem Cylinder.test {X : Base Ω S} {u z y : Box H} {m r : ℝ} {j k : ℕ}
    (h : Cylinder X u y m v r j k) (hu : Same z u) (hy : Same y z) :
    |block X j k - gaussianMoment m v j ^ k| ≤ r := by
  obtain ⟨E,hp,h₁,h₂⟩ := h
  have : (ae ((axis H (j*k-1)).law.restrict E)).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hp)
  have h₃ := ae_restrict_of_ae (s := E) (hy.trans hu (j*k-1))
  obtain ⟨w,⟨h₄,h₅⟩,h₆⟩ := ((h₁.and h₂).and h₃).exists
  rwa [h₆,h₄] at h₅

def Sampling (p : ℕ) (v : ℝ) (m δ : ℝ → ℝ) (X : ℝ → Base Ω S)
    (F : ℝ → Branches H) (R : ℝ → Box H → Box H) (x : ℝ → Box H) :=
  ∀ j, 1 ≤ j → ∀ k ∈ Set.Icc (1:ℕ) 2,
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] 0,
      Cylinder (X a) (proj (F a) (m a) (x a)) (R a ((x a)^(p-1))) (m a) v
        (err p B a (δ a)) j k

theorem Sampling.block_estimates (hs : Sampling p v m δ X F R x)
    (hd : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hpj : ∀ᶠ a in 𝓝[>] 0, Same (x a) (proj (F a) (m a) (x a)))
    (hfix : ∀ᶠ a in 𝓝[>] 0, Same (R a ((x a)^(p-1))) (x a)) :
    BlockEstimates X m v := by
  intro j hj k hk
  obtain ⟨B,hB⟩ := hs j hj k hk
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (err_lim hd p B)
    (Eventually.of_forall fun a => abs_nonneg _) ?_
  filter_upwards [hpj,hfix,hB] with a ha hb hc
  exact hc.test ha hb

/-- All-coordinate projection and L² convergence at *every* moment order.
This implication is uniform over choices of the original fixed point. -/
theorem projection_and_moments (hp : 3 ≤ p) (hc : 0 ≤ c) (hq : q ∈ Icc (0:ℝ) 1)
    (hm : m₀ ∈ Ioo (0:ℝ) 1) (hv : 0 < v) (h : Stable p c q m₀ v)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ht : Tendsto m (𝓝[>] 0) (𝓝 m₀)) (hd : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hδ : ∀ᶠ a in 𝓝[>] 0, 0 ≤ δ a)
    (htest : ∀ᶠ a in 𝓝[>] 0,
      Chord p c a (m a) q v (δ a) C D (F a) (R a) (f a) (g a) (x a))
    (hs : Sampling p v m δ X F R x) :
    (∀ᶠ a in 𝓝[>] 0, Same (x a) (proj (F a) (m a) (x a))) ∧
    ∀ j, 1 ≤ j → Tendsto (fun a => error (X a) (gaussianMoment m₀ v) j)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hpr := project_eventually hp hc hq hm hv h hC hD ht hd hδ htest
  exact ⟨hpr,(hs.block_estimates hd hpr (htest.mono fun _ ht' => ht'.fix)).root_limit hm.2 hv ht⟩

/-- The end of the chain, with the graph-to-game input separated from
the estimates and the one-step evaluation of a projected trial. -/
theorem strict_of_chords (hodd : Odd p) (hp : 3 ≤ p) (hb : 0 < b)
    (hc : c = p * b^2) (hq : q ∈ Icc (0:ℝ) 1)
    (hm : m₀ ∈ Ioo (0:ℝ) 1) (hv : 0 < v) (h : Stable p c q m₀ v)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ht : Tendsto m (𝓝[>] 0) (𝓝 m₀)) (hd : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hδ : ∀ᶠ a in 𝓝[>] 0, 0 ≤ δ a)
    (htest : ∀ᶠ a in 𝓝[>] 0,
      Chord p c a (m a) q v (δ a) C D (F a) (R a) (f a) (g a) (x a))
    (hs : Sampling p v m δ X F R x)
    {value : ℝ → Box H → ℝ}
    (hlimit : ∀ᶠ a in 𝓝[>] 0, Tendsto (Physical.normalized p (b^2/a^2) (Real.artanh a))
      atTop (𝓝 (value a (x a))))
    (heval : ∀ᶠ a in 𝓝[>] 0, ∀ y, Same y (proj (F a) (m a) (x a)) →
        value a y = J (X a) 0 p b a (m a)) :
    ∀ᶠ a in 𝓝[>] 0, Physical.Separates p b a := by
  have hc' : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨hpr,hr⟩ := projection_and_moments hp hc' hq hm hv h hC hD ht hd hδ htest hs
  refine Physical.strict_of_phase (X := X) (m := m) (m₀ := m₀) (v := v) hodd hp hb
    ⟨hm,hv,ht,fun j hj => hr j hj.1⟩ ?_
  filter_upwards [hlimit,heval,hpr] with a hl he ha
  rwa [he _ ha] at hl

end
end OddSpin.Moment
