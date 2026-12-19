module
public import Planting.Common

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

variable {r s r' s' n m d k h : ℕ}

/-- Half of the l1 distance of the two planted laws on the same wiring space. -/
def plantedTV (r r' h n d k : ℕ) :=
  av (allowed n (d*n/k) d k h) (fun e => |density r h e - density r' h e|) / 2

theorem tv_limit (P : Params r s d) (Q : Params r' s' d)
    (hk : r+s = r'+s') (sub : (d:ℝ) < critical r s) (sub' : (d:ℝ) < critical r' s') (h : ℕ) :
    Tendsto (fun n => plantedTV r r' h n d (r+s)) (sizes r s d ⊓ sizes r' s' d) (𝓝 0) := by
  have he := ((common_fluctuations P Q hk sub sub' h).sqrt).div_const 2
  rw [sqrt_zero,zero_div] at he
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (av_nonneg fun _ _ => abs_nonneg _) (by norm_num)) ?_ he
  filter_upwards [(positive_support P h).filter_mono inf_le_left] with n hn
  exact div_le_div_of_nonneg_right (av_root hn.1 _) (by norm_num)

theorem signed_event (r r' h : ℕ) (E : Instance d k n → Prop)
    (hr : 0 < avgZ r n (d*n/k) d k h) (hr' : 0 < avgZ r' n (d*n/k) d k h) :
    plantedLaw r h E - plantedLaw r' h E =
      av (allowed n (d*n/k) d k h)
        (fun e => if E e then density r h e - density r' h e else density r' h e - density r h e) / 2 := by
  let S := allowed n (d*n/k) d k h
  let f := (density r h : Instance d k n → ℝ)
  let g := (density r' h : Instance d k n → ℝ)
  have he (e) : (if E e then f e - g e else g e - f e) =
      2 * ((if E e then f e else 0) - (if E e then g e else 0)) - (f e - g e) := by
    split <;> ring
  rw [planting_eq,planting_eq]
  change av S _ - av S _ = av S (fun e => if E e then f e - g e else g e - f e) / 2
  simp only [he,av_sub,mul_av]
  have ha : av S f = 1 := density_norm hr
  have hb : av S g = 1 := density_norm hr'
  rw [ha,hb,sub_self,sub_zero,mul_div_cancel_left₀ _ (by norm_num)]

theorem tv_max (r r' h : ℕ)
    (hr : 0 < avgZ r n (d*n/k) d k h) (hr' : 0 < avgZ r' n (d*n/k) d k h) :
    IsGreatest {v | ∃ E : Instance d k n → Prop,
      |plantedLaw r h E - plantedLaw r' h E| = v} (plantedTV r r' h n d k) := by
  constructor
  · let E := fun e : Instance d k n => density r' h e ≤ density r h e
    refine ⟨E,?_⟩
    rw [signed_event r r' h E hr hr',abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2), plantedTV]
    congr 1
    have H (e : Instance d k n) :
        (if E e then density r h e - density r' h e else density r' h e - density r h e) =
        |density r h e - density r' h e| := by
      split
      · exact (abs_of_nonneg (sub_nonneg.mpr ‹E e›)).symm
      · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ‹¬E e›)),neg_sub]
    simp only [H]
    exact abs_of_nonneg (av_nonneg fun _ _ => abs_nonneg _)
  · rintro _ ⟨E,rfl⟩
    rw [signed_event r r' h E hr hr',abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2), plantedTV]
    refine div_le_div_of_nonneg_right ((av_abs _ _).trans_eq ?_) (by norm_num)
    exact av_congr fun e _ => by split; rfl; exact abs_sub_comm _ _

end
end Occupy.Statement
