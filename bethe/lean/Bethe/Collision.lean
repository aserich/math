module
public import Bethe.Timing

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n m r i j R s d k : ℕ} {v : T.V}
    {a b c W t δ ε p q : ℝ} (L : T.Timing)

namespace Mask

def loss (Z : T.Mask) (R : ℕ) (v : T.V) (i : ℕ) : ℝ :=
  if Z.use v i ∧ ¬Z.clear (2*R+1) v i then 1 else 0

def penalty (Z : T.Mask) (R : ℕ) := ∫ v, T.star (Z.loss R) v ∂T.μ

theorem loss_m (Z : T.Mask) (R : ℕ) : T.Messages (Z.loss R) :=
  fun i => Measurable.ite ((Z.test i).inter (Z.clear_m _ i).compl) measurable_const measurable_const

theorem loss_nn (Z : T.Mask) (R : ℕ) (v : T.V) (i : ℕ) : 0 ≤ Z.loss R v i := by
  unfold loss;split <;> norm_num

theorem loss_le (Z : T.Mask) (R : ℕ) (v : T.V) (i : ℕ) : Z.loss R v i ≤ 1 := by
  unfold loss;split <;> norm_num

theorem loss_int (Z : T.Mask) (hf : T.FiniteMean) (R : ℕ) : Integrable (T.star (Z.loss R)) T.μ :=
  T.star_int hf (Z.loss_m R) (fun v i _ =>
    (abs_of_nonneg (Z.loss_nn R v i)).trans_le (Z.loss_le R v i))

end Mask
namespace Timing

/-- A grid on [a,2a] with m+1 intervals. -/
def stride (a : ℝ) (m : ℕ) := a/((m:ℝ)+1)
def line (a : ℝ) (m i : ℕ) := a + i*stride a m

theorem stride_pos (ha : 0 < a) (m : ℕ) : 0 < stride a m := div_pos ha (by positivity)
theorem stride_lim (a : ℝ) : Tendsto (stride a) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem line_step (a : ℝ) (m i : ℕ) :
    line a m (i+1) - line a m i = stride a m := by unfold line;push_cast;ring

theorem line_mono (ha : 0 < a) (m : ℕ) : StrictMono (line a m) :=
  strictMono_nat_of_lt_succ fun i => sub_pos.mp (by rw [line_step];exact stride_pos ha m)

@[simp] theorem line_start (a : ℝ) (m : ℕ) : line a m 0 = a := by simp [line]
@[simp] theorem line_stop (a : ℝ) (m : ℕ) : line a m (m+1) = 2*a := by
  simp only [line,stride,Nat.cast_succ,mul_div_cancel₀ _ (by positivity : (m:ℝ)+1 ≠ 0)]
  ring

def epoch (N : ℕ) (a : ℝ) (m i : ℕ) := L.waveMask N (line a m i) (line a m (i+1))

theorem once (ha : 0 < a) {l : ℕ} (h : (L.epoch N a m j).use v i)
    (h' : (L.epoch N a m l).use v i) : j = l := by
  have ht := (L.switch_iff.mp h).2
  have ht' := (L.switch_iff.mp h').2
  rcases lt_trichotomy j l with he|he|he
  · exact ((line_mono ha m).monotone he |>.not_gt (ht'.1.trans_lt ht.2)).elim
  · exact he
  exact ((line_mono ha m).monotone he |>.not_gt (ht.1.trans_lt ht'.2)).elim

theorem loss_sum_le (ha : 0 < a) (m R N : ℕ) (v : T.V) (i : ℕ) :
    ∑ j ∈ range (m+1), (L.epoch N a m j).loss R v i ≤ 1 := by
  by_cases h : ∃ j ∈ range (m+1), (L.epoch N a m j).use v i
  · obtain ⟨j,hj,he⟩ := h
    rw [sum_eq_single_of_mem j hj]
    · exact Mask.loss_le _ _ _ _
    exact fun _ _ hne => ite_eq_right (fun g => hne (L.once ha g.1 he))
  rw [sum_eq_zero (fun j hj => show (L.epoch N a m j).loss R v i = 0 from
    ite_eq_right (fun e => h ⟨j,hj,e.1⟩))]
  exact zero_le_one

theorem penalty_lim (hr : L.Regular) (hf : T.FiniteMean) (ha : 0 < a) (N R : ℕ) :
    Tendsto (fun m => ∑ j ∈ range (m+1), (L.epoch N a m j).penalty R) atTop (𝓝 0) := by
  let f (m) (v : T.V) := ∑ j ∈ range (m+1), T.star ((L.epoch N a m j).loss R) v
  have he (m) : (∑ j ∈ range (m+1), (L.epoch N a m j).penalty R) =
      ∫ v, f m v ∂T.μ :=
    (integral_finsetSum _ (fun j _ => (L.epoch N a m j).loss_int hf R)).symm
  simp_rw [he]
  have ht : Tendsto (fun m => ∫ v, f m v ∂T.μ) atTop (𝓝 (∫ _v, (0:ℝ) ∂T.μ)) := by
    refine tendsto_integral_of_dominated_convergence (F:=f) (fun v => T.degree v)
      (fun m => (integrable_finsetSum _ (fun j _ =>
        (L.epoch N a m j).loss_int hf R)).aestronglyMeasurable) hf ?_ ?_
    · intro m
      refine Eventually.of_forall fun v => ?_
      have hn : 0 ≤ f m v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Mask.loss_nn _ _ _ _
      rw [Real.norm_eq_abs,abs_of_nonneg hn]
      unfold f star
      rw [sum_comm]
      exact (sum_le_sum (s:=T.ports v) fun i _ => L.loss_sum_le ha m R N v i).trans_eq
        (by simp [degree])
    filter_upwards [hr.2 (2*R+1)] with v hv
    have hh : ∀ i ∈ T.ports v, ∀ᶠ m in atTop, ∀ j, (L.epoch N a m j).loss R v i = 0 := by
      intro i hi
      obtain ⟨e,he,h⟩ := L.clears _ N (hv i hi)
      filter_upwards [(stride_lim a).eventually_lt_const he] with m hm j
      exact ite_eq_right (fun h₀ => h₀.2 (h _ _ ((line_step a m j).trans_le hm.le) h₀.1))
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_all_finset _).mpr hh] with m hm
    exact (sum_eq_zero fun j _ => sum_eq_zero fun i hi => hm i hi j).symm
  simpa using ht

end Timing
end
end Bethe.Tree
