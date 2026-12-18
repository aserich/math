module
public import Bethe.FieldSort

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {X : ℝ → T.V → ℝ} {u p : T.V → ℕ → ℝ}


def BranchOf (T : Tree) (c : ℝ) (X : ℝ → T.V → ℝ) := ∀ t, 0 ≤ t → T.On c t (X t)

def magnet (T : Tree) (X : ℝ → T.V → ℝ) (t : ℝ) := T.rootMean (X (max t 0))

theorem magnet_eq (T : Tree) (X : ℝ → T.V → ℝ) (ht : 0 ≤ t) :
    T.magnet X t = T.rootMean (X t) := by rw [magnet,max_eq_left ht]

theorem branch_exists (hc : 0 < c) (hW : T.Bounded W) : ∃ X, T.BranchOf c X := by
  have he (t : ℝ) : ∃ x, T.On c t x := by
    obtain ⟨x,hx⟩ := greatest_exists hc (T.field_bounded hW (le_max_right t 0))
    exact ⟨x,hx.1⟩
  choose X hx using he
  exact ⟨X,fun t _ => hx t⟩

theorem On.mean_mono (hx : T.On c t x) (hy : T.On c s y)
    (hc : 0 < c) (hW : T.Bounded W) (ht : 0 ≤ t) (hs : t < s) :
    T.rootMean x ≤ T.rootMean y := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
  linarith only [hx.support hc hW ht (ht.trans hs.le),hy.support hc hW (ht.trans hs.le) ht]

theorem BranchOf.monotone (h : T.BranchOf c X) (hc : 0 < c) (hW : T.Bounded W) :
    Monotone (T.magnet X) := by
  intro t s hts
  rcases (max_le_max_left 0 hts).eq_or_lt with he|he
  · rw [magnet,magnet,max_comm t,max_comm s,he]
  have hs : max t 0 < max s 0 := by rwa [max_comm t,max_comm s]
  exact (h _ (le_max_right _ _)).mean_mono (h _ (le_max_right _ _)) hc hW (le_max_right _ _) hs

theorem BranchOf.at_continuity (h : T.BranchOf c X) (hc : 0 < c) (hW : T.Bounded W)
    (ht : 0 < t) (hd : ContinuousAt (T.magnet X) t) (hx : T.On c t x) :
    T.rootMean x = T.magnet X t := by
  have hu := hd.continuousWithinAt (s:=Set.Ioi t)
  have hl := hd.continuousWithinAt (s:=Set.Iio t)
  apply le_antisymm
  · apply ge_of_tendsto hu
    filter_upwards [self_mem_nhdsWithin] with s hs
    have he := ht.le.trans (le_of_lt (show t < s from hs))
    rw [magnet_eq T X he]
    exact hx.mean_mono (h s he) hc hW ht.le hs
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with s hs he
  have hu : 0 ≤ s := (show 0 < s from he).le
  rw [magnet_eq T X hu]
  exact (h s hu).mean_mono hx hc hW hu hs

theorem BranchOf.ae_deriv (h : T.BranchOf c X) (hc : 0 < c) (hW : T.Bounded W) :
    ∀ᵐ t : ℝ, DifferentiableAt ℝ (T.magnet X) t := (h.monotone hc hW).ae_differentiableAt

theorem bias_right : Tendsto bias atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨bias_lim,Eventually.of_forall bias_pos⟩

theorem BranchOf.quotients (h : T.BranchOf c X) (hc : 0 < c) (hW : T.Bounded W)
    (ht : 0 < t) (hd : HasDerivAt (T.magnet X) L t) (hx : T.On c t x) :
    Tendsto (fun n => (T.rootMean (X (t+bias n)) - T.rootMean x)/bias n) atTop (𝓝 L) := by
  refine (hd.tendsto_slope_zero_right.comp bias_right).congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply,smul_eq_mul]
  rw [h.at_continuity hc hW ht hd.continuousAt hx,T.magnet_eq X (add_pos ht (bias_pos n)).le,
    div_eq_inv_mul]

end
end Bethe.Tree
