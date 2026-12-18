import Cells
open MeasureTheory ProbabilityTheory Finset Filter Real Selection
open scoped ENNReal NNReal
noncomputable section
namespace Codes.Channel
attribute [local instance] mix_unit

open scoped Classical
variable {Y : Type} [MeasurableSpace Y]
    (K : Bool → Measure Y) [∀ x, IsProbabilityMeasure (K x)]

def Sym := ∃ T : Y ≃ᵐ Y, ∀ x, (K x).map T = K (!x)

def swap (n : ℕ) : Equiv.Perm (Cell Bool n) where
  toFun c i := c (!i)
  invFun c i := c (!i)
  left_inv c := by funext i; simp; rfl
  right_inv c := by funext i; simp; rfl

theorem finite_sym (hs : Sym K) (n : ℕ) (x : Bool) (c : Cell Bool n) :
    quantized K n (!x) c = quantized K n x (swap n c) := by
  obtain ⟨T,ht⟩ := hs
  have hm : (mix K).map T = mix K := by
    rw [mix,Measure.map_smul _ T.measurable.aemeasurable,Fintype.sum_bool,
      Measure.map_add _ _ T.measurable,ht,ht]
    simp [add_comm]
  have h : ∀ᵐ y ∂mix K, ∀ i, likelihood K (T y) i = likelihood K y (!i) := by
    apply ae_all_iff.mpr
    intro i
    have he := T.measurableEmbedding.rnDeriv_map (K (!i)) (mix K)
    rw [ht,hm,Bool.not_not] at he
    exact he.mono fun _ hy => congrArg ENNReal.toReal hy
  change (K (!x)).real (cell K n c) = (K x).real (cell K n (swap n c))
  rw [← ht,Measure.real_def,Measure.map_apply T.measurable (cell_meas K n c)]
  apply measureReal_congr
  filter_upwards [show ∀ᵐ y ∂K x, ∀ i, likelihood K (T y) i = likelihood K y (!i) from ae_iff.mpr (ac K x (ae_iff.mp h))] with y hy
  have he : code n (likelihood K (T y)) = swap n (code n (likelihood K y)) := by
    funext i
    simp [code,swap,hy]
  change code n (likelihood K (T y)) = c ↔ code n (likelihood K y) = swap n c
  rw [he,← (swap n).eq_symm_apply]
  rfl

def awgn (a : ℝ) (v : ℝ≥0) (x : Bool) := gaussianReal (if x then a else -a) v
instance (a : ℝ) (v : ℝ≥0) (x : Bool) : IsProbabilityMeasure (awgn a v x) := by
  unfold awgn; infer_instance

theorem gaussian_sym (a : ℝ) (v : ℝ≥0) : Sym (awgn a v) := by
  refine ⟨MeasurableEquiv.neg ℝ, fun x => ?_⟩
  change (gaussianReal _ _).map (fun x => -x) = _
  cases x <;> simp [awgn,gaussianReal_map_neg]

open OnePool
theorem bms_partition {d k m : ℕ} [NeZero d] [NeZero k]
    (v : Fin k → Fin d) (w : Fin k → Fin m)
    (W : Fin d → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (W i x)]
    (hs : ∀ i, Sym (W i)) (n : ℕ) :
    let U := fun i => quantized (W i) n
    ∃ μ : Belief, SymmetricLaw μ ∧
      (OnePool.ensemble v w U).step 1 (common k μ) = common k μ ∧
      (∀ ν : Belief, scoreBits v w U ν ≤ scoreBits v w U μ) ∧
      Tendsto (entropyBits v w U) atTop (nhds (scoreBits v w U μ)) :=
  (OnePool.Statement.bms v w (fun i => quantized (W i) n)
    (fun i => ⟨swap n,finite_sym _ (hs i) n⟩)).2
end Codes.Channel
