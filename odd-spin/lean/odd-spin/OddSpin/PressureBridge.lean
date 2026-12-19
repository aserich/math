module

public import OddSpin.GaussianCriterion
public import OddSpin.MeshValue

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace OddSpin.Physical

noncomputable section
open OneStep

/-!
# Pressure and the finite-parameter conclusion

The physical model uses counting measure in P, then subtracts
log 2 + λ log cosh β exactly as in (1.2). The compatibility statement
uses a sequence of actual graph pressures, not an arbitrary real called f.
-/

abbrev Bond (p N : ℕ) := Bool × (Fin p → Fin N)

def interaction {p N : ℕ} (e : Bond p N) (s : Fin N → Bool) :=
  sign e.1 * ∏ i, sign (s (e.2 i))

def logZ {p N k : ℕ} (β : ℝ) (E : Fin k → Bond p N) :=
  Real.log (∑ s : Fin N → Bool, Real.exp (β * ∑ i, interaction (E i) s))

def expectedLogZ (p N k : ℕ) (β : ℝ) :=
  (∑ E : Fin k → Bond p N, logZ β E) / (Fintype.card (Fin k → Bond p N):ℝ)

def counting (p : ℕ) (d β : ℝ) (N : ℕ) :=
  (∫ k, expectedLogZ p N k β ∂poissonMeasure (d.toNNReal*N)) / N

def shift (d β : ℝ) := Real.log 2 + d * Real.log (Real.cosh β)

def normalized (p : ℕ) (d β : ℝ) (N : ℕ) :=
  counting p d β N - shift d β

def Separates (p : ℕ) (b a : ℝ) : Prop :=
  0 < b^2/a^2 ∧ 0 < Real.artanh a ∧
    ∃ f : ℝ, Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 f) ∧
      Mesh.unrestricted p b a < f

variable {p : ℕ} {b a : ℝ} {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]

/-- The input is expressed in the counting convention of Part I.
The finite-grid project uses p−1 partners and density d = b²/a². -/
theorem normalize {z d β : ℝ}
    (h : Tendsto (counting p d β) atTop (𝓝 (Real.log 2 + z))) :
    Tendsto (normalized p d β) atTop (𝓝 (z - d * Real.log (Real.cosh β))) := by
  have hh := h.sub_const (shift d β)
  rw [shift,add_sub_add_left_eq_sub] at hh
  exact hh

theorem of_witness (hp : 1 ≤ p) (hb : 0 < b) (ha : 0 < a) (ha' : a ≤ 1/8)
    {m : ℝ} (hm : m ∈ Set.Ioo (0:ℝ) 1) {X : Base Ω S} {t : Tilt Ω S}
    {f : ℝ} (hf : Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 f))
    (hj : J X t p b a m < f) : Separates p b a :=
  ⟨by positivity, Real.artanh_pos ⟨ha,by linarith⟩,f,hf,
    lt_of_le_of_lt (Mesh.le_one_step X t hm hp b ha ha') hj⟩

/-- Corollary 1.1, conditional only on the exact one-step limiting
conclusion and the five L² convergences. The exponent is free to vary. -/
theorem strict_of_phase (hp : Odd p) (hp₃ : 3 ≤ p) (hb : 0 < b)
    {m : ℝ → ℝ} {m₀ v : ℝ} {X : ℝ → Base Ω S}
    (h : Converges X m m₀ v)
    (hmin : ∀ᶠ a : ℝ in 𝓝[>] 0, Tendsto (normalized p (b^2/a^2) (Real.artanh a))
      atTop (𝓝 (J (X a) 0 p b a (m a)))) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Separates p b a := by
  obtain ⟨_,_,_,_,hw⟩ := gaussian_witness hp hp₃ hb h
  filter_upwards [hw,hmin,self_mem_nhdsWithin,
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/8)).filter_mono nhdsWithin_le_nhds]
    with a hw' hmin' ha ha'
  obtain ⟨hm,t,_,ht⟩ := hw'
  exact of_witness hp.pos hb ha ha' hm hmin' ht

/-- A version taking the two outputs of the stationary formula separately:
convergence to the game value and its attainment at the asserted trial. -/
theorem strict_of_attainment (hp : Odd p) (hp₃ : 3 ≤ p) (hb : 0 < b)
    {m : ℝ → ℝ} {m₀ v : ℝ} {X : ℝ → Base Ω S}
    (h : Converges X m m₀ v) {game : ℝ → ℝ}
    (hlimit : ∀ᶠ a : ℝ in 𝓝[>] 0, Tendsto (counting p (b^2/a^2) (Real.artanh a))
      atTop (𝓝 (Real.log 2 + game a)))
    (hattain : ∀ᶠ a : ℝ in 𝓝[>] 0,
      game a - b^2/a^2 * Real.log (Real.cosh (Real.artanh a)) = J (X a) 0 p b a (m a)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Separates p b a := by
  apply strict_of_phase hp hp₃ hb h
  filter_upwards [hlimit,hattain] with a hl ha
  rw [← ha]
  exact normalize hl

end
end OddSpin.Physical
