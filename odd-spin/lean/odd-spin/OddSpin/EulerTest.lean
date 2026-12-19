module
public import OddSpin.TimeVariation
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Heat
noncomputable section
open Replica Clock

/-! # No intermediate plateau

Only positive shifts moving mass *off* the test set are used. The
nonnegative defect has small mean from the supporting-plane bound.
Its averages on all measurable sets are controlled in proportion to
their measure, giving an essential supremum estimate. -/

def CanMove (k : ℕ) (c : ℝ) (q : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ E : Set ℝ, MeasurableSet E → ∃ w : ℝ → ℝ → ℝ,
    Tendsto (fun h => diff (w h) (fun t => q t^k)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ h in 𝓝[>] 0, Profile (w h) ∧
      0 ≤ model k c (reindex (move E h) q) (reindex (move E h) (w h)) -
        model k c q (w h) + r*(h*mass E)

theorem shift_small : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo (0:ℝ) (1/2) :=
  Ioo_mem_nhdsGT (by norm_num)

namespace Reference
variable {k : ℕ} (A : Reference k) {q : ℝ → ℝ} {r : ℝ}

def ceiling (q : ℝ → ℝ) (r : ℝ) :=
  2*(cost k A.c q - cost k A.c A.star) +
    4*lip A.c*A.gapToRef (fun t => q t^k)*A.c + 2*r

theorem euler (hk : 0 < k) (hq : Profile q) (hm : CanMove k A.c q r) :
    ∀ᵐ t ∂unit, A.defect (q t) ≤ A.ceiling q r := by
  apply ae_le_of_forall_setIntegral_le (A.defect_int hq) (integrable_const (A.ceiling q r))
  intro E hE _
  obtain ⟨w,hw,hm⟩ := hm E hE
  have hd : Tendsto (fun h => (A.driftError h E q + 2*r)*mass E)
      (𝓝[>] 0) (𝓝 ((A.driftError 0 E q + 2*r)*mass E)) :=
    (show Continuous (fun h => (A.driftError h E q + 2*r)*mass E) by
      unfold driftError; fun_prop).continuousWithinAt
  have hr := hd.add (hw.const_mul (4*A.c + 4*lip A.c*A.c^2*mass E))
  have h : -bias E (fun t => A.defect (q t)) ≤
      (A.driftError 0 E q + 2*r)*mass E + (4*A.c + 4*lip A.c*A.c^2*mass E)*0 := by
    apply ge_of_tendsto hr
    filter_upwards [shift_small,hm] with h h₁ h₂ using A.moved E hq h₂.1 h₁ h₂.2
  have hh := mul_le_mul_of_nonneg_right (A.support_bound hk hq) (mass_nn E)
  unfold bias driftError at h
  rw [setIntegral_const, smul_eq_mul]
  change _ ≤ mass E*A.ceiling q r
  unfold ceiling
  linarith only [hh,h]

def spreadSet (e : ℝ) := insert (0:ℝ) (near A.q '' {y ∈ Icc (0:ℝ) 1 | A.defect y ≤ e})
def spread (e : ℝ) := sSup (A.spreadSet e)

lemma spread_bd (e : ℝ) : BddAbove (A.spreadSet e) := by
  refine ⟨1,?_⟩
  rintro t (rfl|⟨y,⟨hy,_⟩,rfl⟩)
  · exact zero_le_one
  · exact (min_le_left _ _).trans ((abs_of_nonneg hy.1).trans_le hy.2)

lemma spread_nn (e : ℝ) : 0 ≤ A.spread e := le_csSup (A.spread_bd e) (mem_insert _ _)

lemma spread_to_zero {X : Type*} {l : Filter X} {e : X → ℝ} (ht : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => A.spread (e i)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le
    (A.spread_nn _),fun ε he => ?_⟩
  obtain ⟨δ,hd,h⟩ := A.isolate (half_pos he)
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with i hi
  apply lt_of_le_of_lt _ (half_lt_self he)
  refine csSup_le ⟨0,mem_insert _ _⟩ ?_
  rintro t (rfl|⟨y,⟨hy,hl⟩,rfl⟩)
  · exact (half_pos he).le
  · exact le_of_not_gt (fun hg => hi.not_ge ((h _ hy hg.le).trans hl))

theorem uniform_bound (hk : 0 < k) (hq : CDF q) (hm : CanMove k A.c q r) :
    ∀ᵐ t ∂unit, |q t - plateau (A.mark q).val A.q t| ≤ A.spread (A.ceiling q r) := by
  filter_upwards [rounded hq A.hq.1.le,A.euler hk hq.toProfile hm] with t he hd
  rw [mark,he]
  exact le_csSup (A.spread_bd _) (Or.inr ⟨q t,⟨hq.range t,hd⟩,rfl⟩)

end Reference
end
end OddSpin.Heat

