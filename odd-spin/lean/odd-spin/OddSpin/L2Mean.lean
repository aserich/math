module
public import OddSpin.EvenTerms
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # RMS control of bounded tests -/

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {f g : Ω → ℝ}

structure Test (f : Ω → ℝ) : Prop where
  meas : Measurable f
  bd : ∃ C, ∀ x, |f x| ≤ C

lemma Test.int (h : Test f) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨_,hh⟩ := h.bd
  exact Replica.bounded h.meas hh

lemma Test.mul (h : Test f) (h' : Test g) : Test (fun x => f x*g x) := by
  obtain ⟨r,hr⟩ := h.bd
  obtain ⟨s,hs⟩ := h'.bd
  exact ⟨h.meas.mul h'.meas,r*s,fun x => by
    rw [abs_mul]; exact mul_le_mul (hr x) (hs x) (abs_nonneg _) ((abs_nonneg _).trans (hr x))⟩

lemma Test.pow (h : Test f) (i : ℕ) : Test (fun x => f x ^ i) := by
  obtain ⟨r,hr⟩ := h.bd
  exact ⟨h.meas.pow_const _,r^i,fun x => by rw [abs_pow]; gcongr; exact hr x⟩

lemma Test.abs (h : Test f) : Test (fun x => |f x|) := ⟨continuous_abs.measurable.comp h.meas,by simpa using h.bd⟩

lemma Test.comp {Ω' : Type} [MeasurableSpace Ω'] {u : Ω' → Ω} (h : Test f)
    (hu : Measurable u) : Test (fun x => f (u x)) := by
  obtain ⟨r,hr⟩ := h.bd
  exact ⟨h.meas.comp hu,r,fun x => hr _⟩

lemma Reads.test {n : ℕ} {ms : List ℝ} {p : Shape → ℝ} (h : Reads n ms p) : Test p :=
  ⟨h.meas,h.bound⟩

def rms (μ : Measure Ω) (f : Ω → ℝ) := Real.sqrt (∫ x, f x^2 ∂μ)
lemma rms_nn (μ : Measure Ω) (f : Ω → ℝ) : 0 ≤ rms μ f := Real.sqrt_nonneg _
lemma rms_sq (μ : Measure Ω) (f : Ω → ℝ) : (rms μ f)^2 = ∫ x, f x^2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma rms_mono (h : Test f) (h' : Test g) (hb : ∀ᵐ x ∂μ, |f x| ≤ |g x|) :
    rms μ f ≤ rms μ g := by
  apply Real.sqrt_le_sqrt
  exact integral_mono_ae ((h.pow 2).int _) ((h'.pow 2).int _) (hb.mono fun _ hh =>
    sq_le_sq.mpr hh)

omit [IsFiniteMeasure μ] in
lemma rms_preserve {Ω' : Type} [MeasurableSpace Ω'] {μ' : Measure Ω'} {u : Ω' → Ω}
    (h : Test f) (he : MeasurePreserving u μ' μ) :
    rms μ' (fun x => f (u x)) = rms μ f := by
  unfold rms
  rw [← he.map_eq,integral_map he.measurable.aemeasurable ((h.pow 2).meas.aestronglyMeasurable)]

lemma cs (μ : Measure Ω) [IsFiniteMeasure μ] (h : Test f) (h' : Test g) :
    |∫ x, f x * g x ∂μ| ≤ rms μ f * rms μ g := by
  have hp (z : ℝ) : 0 ≤ (∫ x, f x ^ 2 ∂μ) * (z*z) +
      (2 * ∫ x, f x * g x ∂μ) * z + (∫ x, g x ^ 2 ∂μ) := by
    have a := (h.pow 2).int μ
    have b := (h.mul h').int μ
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (a.mul_const _) ((b.const_mul _).mul_const _),
      ← integral_add (show Integrable (fun x => f x^2*(z*z)+2*(f x*g x)*z) μ from (a.mul_const _).add ((b.const_mul _).mul_const _)) ((h'.pow 2).int μ)]
    exact integral_nonneg fun x => by change 0 ≤ _; nlinarith [sq_nonneg (f x * z + g x)]
  have hq := discrim_le_zero hp
  unfold discrim at hq
  apply le_of_sq_le_sq _ (mul_nonneg (rms_nn ..) (rms_nn ..))
  rw [sq_abs,mul_pow,rms_sq,rms_sq]
  nlinarith


end
end OddSpin.Layer
