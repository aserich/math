module
public import OddSpin.BlendRule

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # From comparison against bounded tests to essential supremum -/

open Set Moment
variable {x y z : Box forest} {i : ℕ} {C a b c δ : ℝ} {ms : List ℝ}

def closeAt (x y : Box forest) (i : ℕ) (C : ℝ) :=
  ∀ᵐ t ∂(axis forest i).law, |x i t - y i t| ≤ C

lemma sign_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ)
    (h : ∀ s, MeasurableSet s → |∫ t in s, f t ∂μ| ≤ C*μ.real s) :
    ∀ᵐ t ∂μ, |f t| ≤ C := by
  have hl : (fun _ => -C) ≤ᵐ[μ] f := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hf ?_
    intro s hs _
    rw [setIntegral_const,smul_eq_mul,mul_neg,mul_comm]
    exact (abs_le.mp (h s hs)).1
  have hu : f ≤ᵐ[μ] fun _ => C := by
    refine ae_le_of_forall_setIntegral_le hf (integrable_const _) ?_
    intro s hs _
    rw [setIntegral_const,smul_eq_mul,mul_comm]
    exact (abs_le.mp (h s hs)).2
  exact (hl.and hu).mono fun _ ht => abs_le.mpr ht

lemma probe_uniform (hx : Cube x) (hy : Cube y)
    (h : ∀ v : Shape → ℝ, Test v → (∀ T, |v T| ≤ 1) →
        |probe i v x - probe i v y| ≤ C*radius (degree i) v) :
    closeAt x y i C := by
  apply (view_ae (i:=i) (p:=fun t => |x i t-y i t| ≤ C)
    (measurableSet_le (continuous_abs.measurable.comp ((hx.meas i).sub (hy.meas i))) measurable_const)).mpr
  let f := Tree.raw x (degree i)
  let g := Tree.raw y (degree i)
  have hf := (raw_test hx (degree i)).int (law (degree i))
  have hg := (raw_test hy (degree i)).int (law (degree i))
  suffices ∀ᵐ T ∂law (degree i), |f T-g T| ≤ C by
    simpa only [f,g,raw_at] using this
  refine sign_bound (f:=fun T => f T-g T) (hf.sub hg) ?_
  intro s hs
  let v : Shape → ℝ := s.indicator 1
  have hv (T) : |v T| ≤ 1 := by by_cases ht : T ∈ s <;> simp [v,ht]
  have he : radius (degree i) v = (law (degree i)).real s := by
    rw [radius,←integral_indicator_one hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun T => by by_cases ht : T ∈ s <;> simp [v,ht]
  have hq := h v ⟨measurable_one.indicator hs,1,hv⟩ hv
  rw [he] at hq
  have hp (u : Box forest) :
      probe i v u = ∫ T in s, Tree.raw u (degree i) T ∂law (degree i) := by
    rw [←integral_indicator hs]
    exact integral_congr_ae (Eventually.of_forall fun T => by by_cases ht : T ∈ s <;> simp [v,ht])
  rw [hp,hp] at hq
  rw [integral_sub (show IntegrableOn f s (law _) from hf.integrableOn) hg.integrableOn]
  exact hq

lemma no_overflow (h : closeAt x y 0 δ) :
    overflow δ (pair x) (pair y) = 0 := by
  apply integral_eq_zero_of_ae
  exact h.mono fun t ht => max_eq_right (sub_nonpos.mpr ht)

def allowance (c a b δ : ℝ) (i : ℕ) :=
  c*(2^degree i*8192*(a^2+b^2) + 2^degree i*64*δ)

theorem finite_uniform (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (hb : Tiny b)
    (y z : Mark ms) (hδ : 0 ≤ δ) (h : closeAt (vec z) (vec y) 0 δ) (i : ℕ) :
    closeAt (reply c hb z) (reply c ha y) i (allowance c b a δ i) := by
  apply probe_uniform (reply_cube ..) (reply_cube ..)
  intro v hv hw
  have hv' := compare_old ho hc ha hb y z i hv hw hδ
  rw [no_overflow h] at hv'
  exact hv'.trans_eq (by unfold allowance; ring)

lemma uniform_self (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (hb : Tiny b)
    (y : Mark ms) :
    closeAt (reply c ha y) (reply c hb y) 0 (c*32768*(a^2+b^2)) := by
  convert finite_uniform ho hc hb ha y y le_rfl
    (Eventually.of_forall (by intro t; simp)) 0 using 1
  unfold allowance degree; ring


end
end OddSpin.Layer
