import Symmetry
import TypedOutputs
open Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel
noncomputable section
namespace Codes.Coding
variable {Y : Type} [MeasurableSpace Y]
variable {d m k : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
    (W : Fin d → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (W i x)]

attribute [local instance] mix_unit
theorem sym_bins (K : Bool → Measure Y) [∀ x, IsProbabilityMeasure (K x)] (hs : Sym K)
    (n : ℕ) (c : Cell Bool n) :
    bins K n (mix K) (Codes.Channel.swap n c) = bins K n (mix K) c := by
  have he (z : Cell Bool n) :
      bins K n (mix K) z = (quantized K n false z + quantized K n true z)/2 := by
    change (mix K).real (cell K n z) = ((K false).real _ + (K true).real _)/2
    simp only [Measure.real_def,mix,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,
      Fintype.card_bool,Fintype.sum_bool]
    norm_num
    rw [ENNReal.toReal_add (measure_ne_top (K true) _) (measure_ne_top (K false) _)]
    ring
  rw [he,he,← finite_sym K hs,← finite_sym K hs]
  simp [add_comm]

theorem invariant (K : Bool → Measure Y) [∀ x, IsProbabilityMeasure (K x)] (hs : Sym K)
    (n : ℕ) : Invariant complement (finiteObs K n) := by
  intro f
  let G := fun c => bins K n (mix K) c * f (average K n c)
  refine Eq.trans ?_ (Equiv.sum_comp (Codes.Channel.swap n) G)
  refine sum_congr rfl fun c _ => ?_
  have he : average K n c ∘ complement = average K n (Codes.Channel.swap n c) := by
    funext x
    simp only [Codes.Channel.average,Function.comp_apply,complement,sym_bins K hs,finite_sym K hs]
  dsimp only [G]
  rw [he,sym_bins K hs]

def design (v : Fin k → Fin d) (w : Fin k → Fin m) (L : Fin d → Rate Bool) :
    Profile Bool Unit d m k :=
  ⟨fun _ => fair,L,v,w,fun r => hard (atCheck w r),fun _ => ()⟩

def exactChannel (i : Fin d) := Codes.Channel.full (W i)
def coarse (n : ℕ) (i : Fin d) := finiteObs (W i) n

theorem finite_good (n : ℕ) : (design v w (coarse W n)).Good 2 := by
  refine ⟨by norm_num,fun i => ?_,fun _ => hard_block _,?_⟩
  · simpa only [Fintype.card_bool,Nat.cast_ofNat] using! finite_block (W i) n
  exact localized w (fun _ => Selection.Dist.uniform Unit) (fun _ _ => 1)

theorem binary (hs : ∀ i, Sym (W i)) (n : ℕ) :
    Binary (design v w (coarse W n)) 2 :=
  ⟨finite_good v w W n,fun _ => rfl,fun _ => rfl,fun i => invariant _ (hs i) n⟩

theorem exact_chan (i : Fin d) : Chan (exactChannel W i) 2 := by
  simpa only [Fintype.card_bool,Nat.cast_ofNat] using! full_chan (W i)

theorem functional_ct (hs : ∀ i, Sym (W i)) (n : ℕ) :
    Continuous (functional (design v w (coarse W n))) := by
  have h := binary v w W hs n
  have ht : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hu : Continuous (common k) := continuous_pi fun _ => continuous_id
  rw [funext (OnePool.cancel h.good h.exact)]
  simp only [Profile.value,← h.good.objective ht]
  exact continuous_const.add (((h.good.ready.sound.J_ct
    (stage_allowed _ _ h.good.ready.ge ht)).comp hu).div_const _)

theorem step_ct (n : ℕ) (i : Fin k) :
    Continuous (fun x => (design v w (coarse W n)).step 1 (common k x) i) := by
  have h := finite_good v w W n
  have ht : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hu : Continuous (common k) := continuous_pi fun _ => continuous_id
  simp only [← h.recursion ht]
  exact (continuous_apply i).comp ((h.ready.sound.B_ct
    (stage_allowed _ _ h.ready.ge ht)).comp hu)
end Codes.Coding
