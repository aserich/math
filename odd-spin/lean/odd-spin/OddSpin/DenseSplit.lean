module
public import OddSpin.MassGap

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Heat
noncomputable section
open Replica

/-! # Rounding a monotone profile at half the height -/

def low (q : ℝ) (y : ℝ → ℝ) := insert (0:ℝ) {t ∈ Ioc (0:ℝ) 1 | y t < q/2}

lemma low_nn (q : ℝ) (y : ℝ → ℝ) : (low q y).Nonempty := ⟨0,mem_insert _ _⟩
lemma low_up (q : ℝ) (y : ℝ → ℝ) : (1:ℝ) ∈ upperBounds (low q y) := by
  rintro t (rfl|ht)
  · exact zero_le_one
  · exact ht.1.2

def splitAt (q : ℝ) (y : ℝ → ℝ) : Coeff :=
  ⟨sSup (low q y), le_csSup ⟨1,low_up q y⟩ (mem_insert _ _), csSup_le (low_nn q y) (low_up q y)⟩

def near (q u : ℝ) := min |u| |u-q|
lemma near_cont (q : ℝ) : Continuous (near q) := by unfold near; fun_prop
lemma near_pos (q u : ℝ) : 0 ≤ near q u := le_min (abs_nonneg _) (abs_nonneg _)

variable {y : ℝ → ℝ} {q : ℝ} {k : ℕ}

theorem rounded (hy : CDF y) (hq : 0 ≤ q) :
    ∀ᵐ t ∂unit, |y t-plateau (splitAt q y).val q t| = near q (y t) := by
  have he : ∀ᵐ t ∂volume, t ≠ (splitAt q y).val := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_of_ae (s:=Ioc (0:ℝ) 1) he,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))]
    with t hne ht
  rw [plateau,near]
  have hn := (hy.range t).1
  rw [abs_of_nonneg hn]
  rcases lt_or_gt_of_ne hne with hl|hh
  · obtain ⟨u,hu,hu'⟩ := exists_lt_of_lt_csSup (low_nn q y) hl
    have h : y t < q/2 := by
      rcases hu with (rfl|hu)
      · exact False.elim (not_lt_of_ge ht.1.le hu')
      exact (hy.mono hu'.le).trans_lt hu.2
    rw [ite_eq_right (not_lt.mpr hl.le),sub_zero,abs_of_nonneg hn,
      abs_of_nonpos (by linarith : y t - q ≤ 0),min_eq_left (by linarith)]
  have h : q/2 ≤ y t := le_of_not_gt fun h =>
    hh.not_ge (le_csSup ⟨1,low_up q y⟩ (Or.inr ⟨ht,h⟩))
  rw [ite_eq_left hh,min_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]

lemma plateau_dist (m r : Coeff) (hq : q ∈ Icc (0:ℝ) 1) :
    diff (plateau m.val q) (plateau r.val q) = |m.val-r.val| *q := by
  have h (a b : Coeff) (ha : a ≤ b) :
      diff (plateau a.val q) (plateau b.val q) = |a.val-b.val| * q := by
    have he (t : ℝ) :
        |plateau a.val q t-plateau b.val q t| = plateau a.val q t-plateau b.val q t := by
      apply abs_of_nonneg
      have hx : a.val ≤ b.val := ha
      unfold plateau
      split <;> split <;> linarith [hq.1]
    unfold diff
    simp_rw [he]
    rw [integral_sub (plateau_profile a hq).mean (plateau_profile b hq).mean,
      plateau_integral a q (fun x => x),plateau_integral b q (fun x => x),
      abs_of_nonpos (sub_nonpos.mpr (show a.val ≤ b.val from ha))]
    ring
  rcases le_total m r with h'|h'
  · exact h m r h'
  simpa only [diff,abs_sub_comm (plateau r.val q _) (plateau m.val q _),abs_sub_comm r.val m.val]
    using h r m h'

namespace Reference
variable (A : Reference k)

def mark (y : ℝ → ℝ) := splitAt A.q y
def snap (y : ℝ → ℝ) := plateau (A.mark y).val A.q

lemma snap_cdf (y : ℝ → ℝ) : CDF (A.snap y) := plateau_profile _ ⟨A.hq.1.le,A.hq.2.le⟩

lemma isolate {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ t ∈ Icc (0:ℝ) 1, ε ≤ near A.q t → r ≤ A.defect t := by
  refine positive_off_zero isCompact_Icc A.defect_cont (near_cont _) ?_ he
  intro t ht h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  exact A.defect_pos ⟨ht.1.lt_of_ne (Ne.symm (abs_pos.mp h₁)),ht.2⟩
    (sub_ne_zero.mp (abs_pos.mp h₂))

lemma round_est (hk : 0 < k) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ y, CDF y → diff y (A.snap y) ≤ ε + 2*(cost k A.c y-cost k A.c A.star)/r := by
  obtain ⟨r,hr,h⟩ := A.isolate he
  refine ⟨r,hr,fun y hy => ?_⟩
  unfold snap mark
  rw [diff,integral_congr_ae (rounded hy A.hq.1.le)]
  have hw := A.defect_int hy.toProfile
  calc
    _ ≤ ∫ t, ε + A.defect (y t)/r ∂unit := by
      refine integral_mono (eval_int unit (near_cont _) hy.meas hy.range)
        ((integrable_const _).add (hw.div_const _)) fun t => ?_
      change near _ _ ≤ ε + _/r
      have h' := A.defect_nonneg hk (hy.range t)
      rcases lt_or_ge (near A.q (y t)) ε with h₁|h₁
      · exact h₁.le.trans (le_add_of_nonneg_right (div_nonneg h' hr.le))
      have h₂ := (le_div_iff₀ hr).mpr ((one_mul r).trans_le (h _ (hy.range t) h₁))
      exact (min_le_left _ _).trans ((hy.abs t).trans (h₂.trans (le_add_of_nonneg_left he.le)))
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hw.div_const _),integral_div,integral_const]
      simp only [probReal_univ,one_smul]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by
        linarith [A.support_bound hk hy.toProfile]) hr.le)

end Reference
end
end OddSpin.Heat

