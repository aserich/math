module
public import Cycles.IndexedCluster

@[expose] public section
namespace Cycles.Indexed
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

variable {G : Indexed} {a b c d i j k l r s v w x y : ℕ} {e : Link}

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}

theorem cutoff_integral (hf : ∀ k, Integrable (f k) μ)
    (he : ∀ k, 0 < k → ∀ x, |g x - f k x| ≤ C / k) :
    Integrable g μ ∧ (∀ k : ℕ, 0 < k → |(∫ x, g x ∂μ) - ∫ x, f k x ∂μ| ≤ C / k) ∧
    Tendsto (fun k => ∫ x, f k x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have ht : Tendsto (fun k : ℕ => C / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm : AEStronglyMeasurable g μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hf k).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact he k hk x
  have hg : Integrable g μ := by
    refine ((hf 1).norm.add (integrable_const C)).mono' hm (Eventually.of_forall fun x => ?_)
    have ha := he 1 (by decide) x
    rw [Nat.cast_one,div_one] at ha
    simpa [Real.norm_eq_abs,add_comm] using
      (abs_add_le (g x - f 1 x) (f 1 x)).trans (add_le_add ha (le_refl |f 1 x|))
  have hi (k : ℕ) (hk : 0 < k) : |(∫ x, g x ∂μ) - ∫ x, f k x ∂μ| ≤ C / k := by
    rw [← integral_sub hg (hf k),← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (hg.sub (hf k)).norm (integrable_const _)
        (fun x => by rw [Real.norm_eq_abs]; exact he k hk x)).trans_eq (by simp))
  refine ⟨hg,hi,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact hi k hk
end

variable (G v) (q w : ℝ) (p : EdgeRule s)

/-- The literal root score on the whole graph. No size cutoff enters
the definition of the open component on the right. -/
def score (z : Sample Link) :=
  (1:ℝ)/2 * (∑ e ∈ G.star v, G.edgeTerm p z w e) + log q * G.reciprocal p z v

def expected := ∫ z, G.score v q w p z ∂iid

def partialScore (k : ℕ) (z : Sample Link) :=
  (G.cut v (Graph.radius s k)).score q w p (G.center v (Graph.radius s k)) k
    (G.restrict v (Graph.radius s k) z)

theorem score_error (k : ℕ) (hk : 0 < k) (z : Sample Link) :
    |G.score v q w p z - G.partialScore v q w p k z| ≤ |log q| / k := by
  have hr : k+1 + (2*s+2) ≤ Graph.radius s k := by unfold Graph.radius; omega
  have he := cutoff (G:=G) (v:=v) (p:=p) (z:=z) hr hk
  simp only [score,partialScore,Graph.score,
    star_sum p z w v (Graph.radius s k) G (by omega), add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  rw [abs_of_nonneg he.1]
  exact (mul_le_mul_of_nonneg_left he.2 (abs_nonneg _)).trans_eq (by ring)

theorem integrable_partial (k : ℕ) : Integrable (G.partialScore v q w p k) iid :=
  (G.restrict_law v _).integrable_comp_of_integrable ((G.cut v _).score_int q w p _ _)

theorem score_integrable : Integrable (G.score v q w p) iid :=
  (cutoff_integral (G.integrable_partial v q w p) (G.score_error v q w p)).1

theorem finite_expectation (k : ℕ) : (∫ z, G.partialScore v q w p k z ∂iid) =
    Graph.rootScore q w p k (G.view v (Graph.radius s k)) := by
  let r := Graph.radius s k
  have hm := G.restrict_law v r
  exact (integral_map hm.measurable.aemeasurable
    ((G.cut v r).meas_score q w p (G.center v r) k).aestronglyMeasurable).symm.trans
      (by rw [hm.map_eq]; rfl)

theorem expected_error (k : ℕ) (hk : 0 < k) :
    |G.expected v q w p - Graph.rootScore q w p k (G.view v (Graph.radius s k))| ≤
      |log q| / k := by
  rw [← finite_expectation]
  exact (cutoff_integral (G.integrable_partial v q w p) (G.score_error v q w p)).2.1 k hk

end
end Cycles.Indexed
