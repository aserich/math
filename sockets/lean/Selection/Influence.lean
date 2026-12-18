module
public import Selection.PoissonVariance

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

def diffRate (L : Rate S) (i j : S) := L fun v => |v i - v j|

theorem Valid.diff_bound (r : Valid L b) (i j : S) : diffRate L i j ≤ b * mass L := by
  rw [← r.const]
  refine Supports.le r.supp r.toRules ((continuous_apply i).sub (continuous_apply j)).abs
    continuous_const ?_
  intro v hv
  exact abs_le.mpr ⟨by linarith [(hv i).1,(hv j).2],by linarith [(hv i).2,(hv j).1]⟩

theorem Valid.diff_nonneg (r : Valid L b) (i j : S) : 0 ≤ diffRate L i j :=
  r.supp ((continuous_apply i).sub (continuous_apply j)).abs fun _ _ => abs_nonneg _

variable [Fintype S] {D : ℝ}

theorem Marked.conditional_shift (r : Marked L a b) (hf : BTest f)
    (h : Insertion f a b D) (hu : 0 ≤ u) (i : S)
    {w : (S → ℝ) → ℝ} (hw : Continuous w)
    (h0 : ∀ v, 0 ≤ v → 0 ≤ w v) (hle : ∀ v, w v ≤ v i) :
    |raw (tilt L (fun v => v i)) f u - raw (tilt L w) f u| ≤
      D * (L (fun v => v i) - L w) := by
  let z := fun v : S → ℝ => v i - w v
  have hz : Continuous z := (continuous_apply i).sub hw
  have g := r.tilted hw h0
  have l := r.tilted hz (fun v _ => sub_nonneg.mpr (hle v))
  have he : Same (tilt L (fun v => v i)) (tilt L z + tilt L w) := by
    refine ⟨fun F hF => ?_⟩
    rw [← tilt_add r.toRegular hz hw F hF]
    simp only [z,sub_add_cancel]
  rw [he.raw_eq (r.condition i).toRegular hf.ct,l.raw_rate g.toValid hf.growth]
  have hh := l.raw_shift (hf.raw_test g.toValid) (h.raw hf g) hu
  rwa [tilt_mass,r.sub (continuous_apply i) hw] at hh

/-- Two conditional means are compared by keeping their common tilted
    intensity and adding the two nonnegative remainders separately. -/
theorem Marked.influence (r : Marked L a b) (hf : BTest f)
    (h : Insertion f a b D) (hu : 0 ≤ u) (i j : S) :
    |raw (tilt L (fun v => v i)) f u - raw (tilt L (fun v => v j)) f u| ≤
      D * diffRate L i j := by
  let w := fun v : S → ℝ => min (v i) (v j)
  have hw : Continuous w := (continuous_apply i).min (continuous_apply j)
  have h0 : ∀ v, 0 ≤ v → 0 ≤ w v := fun _ hv => le_min (hv i) (hv j)
  have hi := r.conditional_shift hf h hu i hw h0 (fun _ => min_le_left _ _)
  have hj := r.conditional_shift hf h hu j hw h0 (fun _ => min_le_right _ _)
  rw [abs_sub_comm] at hj
  refine (abs_sub_le _ _ _).trans ((add_le_add hi hj).trans_eq ?_)
  rw [← mul_add,← r.sub (continuous_apply i) hw,← r.sub (continuous_apply j) hw]
  have h1 : Continuous (fun v => v i - w v) := (continuous_apply i).sub hw
  have h2 : Continuous (fun v => v j - w v) := (continuous_apply j).sub hw
  rw [← r.add h1 h2,diffRate]
  refine congrArg (D * ·) (congrArg L (funext fun v => ?_))
  unfold w
  rcases _root_.le_total (v i) (v j) with hh|hh
  · rw [min_eq_left hh,abs_of_nonpos (sub_nonpos.mpr hh)]
    ring
  rw [min_eq_right hh,abs_of_nonneg (sub_nonneg.mpr hh)]
  ring

end
end Selection

