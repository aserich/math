module
public import Bethe.ExcessSteps

@[expose] public section
namespace Bethe.Excess
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {T : Tree} {c w t a b p z : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

theorem lipschitz (hc : 1 ≤ c) (hf : T.FiniteMean) :
    LipschitzOnWith ⟨intensity T,intensity_nn T⟩ (gap T c) (Set.Ici 0) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  have he {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      dist (gap T c a) (gap T c b) ≤ intensity T * dist a b := by
    rw [dist_comm,dist_comm a b,Real.dist_eq,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (monotone hc hf ha hab)),abs_of_nonneg (sub_nonneg.mpr hab)]
    have h := increment_le hc ha (sub_nonneg.mpr hab) hf
    rw [add_sub_cancel] at h
    linarith only [h]
  intro a ha b hb
  rcases le_total a b with h|h
  · exact he ha h
  rw [dist_comm,dist_comm a b]
  exact he hb h

theorem continuous (hc : 1 ≤ c) (hf : T.FiniteMean) : ContinuousOn (gap T c) (Set.Ici 0) :=
  (lipschitz hc hf).continuousOn

theorem zero (hc : 0 < c) (hf : T.FiniteMean) : gap T c 0 = 0 := by
  refine le_antisymm ?_ (nonnegative hc le_rfl hf)
  obtain ⟨x,_,hx,_,he⟩ := optimizer hc le_rfl hf
  rw [he,payoff]
  refine integral_nonpos fun v => add_nonpos (sub_nonpos.mpr ?_) ?_
  · simpa only [Real.exp_zero] using site_bound hc 0 (hx.unit hc v)
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  apply sum_nonpos
  intro i _
  simpa [bond,baseBond] using (K_bounds hc (le_refl 0) (hx.ok v) (hx.ok (T.move v i))).2

/-- Threshold with value +∞ if the set is empty. -/
def onset (T : Tree) (c : ℝ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {a : ℝ | 0 < a ∧ 0 < gap T c a})

theorem strict (hc : 1 ≤ c) (hf : T.FiniteMean) (hw : 0 < w) :
    0 < gap T c w ↔ onset T c < ENNReal.ofReal w := by
  rw [onset,sInf_lt_iff]
  constructor
  · intro h
    have hi := intensity_nn T
    let s := min (w/2) (gap T c w / (2*(intensity T+1)))
    have hs : 0 < s := by unfold s;positivity
    have he : 0 < w-s := by linarith only [show s ≤ w/2 from min_le_left _ _,hw]
    have hl := (le_div_iff₀ (by positivity : 0 < 2*(intensity T+1))).mp
      (show s ≤ gap T c w / (2*(intensity T+1)) from min_le_right _ _)
    have hg := increment_le hc he.le hs.le hf
    rw [sub_add_cancel] at hg
    exact ⟨_,⟨w-s,⟨he,by linarith only [hg,hl,hs,h]⟩,rfl⟩,
      (ENNReal.ofReal_lt_ofReal_iff hw).mpr (sub_lt_self _ hs)⟩
  rintro ⟨_,⟨a,⟨ha,h⟩,rfl⟩,he⟩
  exact h.trans_le (monotone hc hf ha.le ((ENNReal.ofReal_lt_ofReal_iff hw).mp he).le)

theorem disordered (hc : 1 ≤ c) (hf : T.FiniteMean) (hw : 0 ≤ w) :
    gap T c w = 0 ↔ ENNReal.ofReal w ≤ onset T c := by
  obtain rfl|hp := hw.eq_or_lt
  · simp [zero (zero_lt_one.trans_le hc) hf]
  rw [← not_lt,← strict hc hf hp,not_lt]
  exact ⟨fun h => h.le,fun h => h.antisymm (nonnegative (zero_lt_one.trans_le hc) hp.le hf)⟩

end
end Bethe.Excess
