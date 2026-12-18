module
public import Dilute.Bound

@[expose] public section
namespace Selection.Dilute
open Real Finset MeasureTheory Filter Topology
noncomputable section

theorem margin_ct (a d : ℝ) : ContinuousAt (margin a d) 0 := by
  have he : ContinuousAt (fun r : ℝ => phi (1+a^2*(1-2*(d*r)))) 0 :=
    phi_ct.continuousAt.comp (by fun_prop)
  have hn : 1 - (0:ℝ) ≠ 0 := by norm_num
  have hn' := pow_ne_zero 2 hn
  unfold margin penalty
  exact ((show ContinuousAt (fun r : ℝ => d * (1-d*r)) 0 by fun_prop).mul he).sub
    ((continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop) hn)).add
      (ContinuousAt.div (by fun_prop) (by fun_prop) hn'))

theorem strict_trial {a d : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < d)
    (h : phi (1+a) < d*phi (1+a^2)) :
    ∃ μ : Statement.Law Bool, (∀ c, Statement.mean μ (fun x => x c) = prior c) ∧
      0 < Statement.J prior (W a) (d/2) μ := by
  have h₀ : 0 < margin a d 0 := by simpa [margin,penalty,sub_pos] using h
  have h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < margin a d r :=
    ((margin_ct a d).eventually (lt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ r in 𝓝[>] (0:ℝ), d*r < 1/2 :=
    (((continuous_const (y:=d)).mul continuous_id).continuousAt (x:=(0:ℝ)) |>.eventually
      (gt_mem_nhds (show d*id 0 < 1/2 by norm_num))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hp,hs,hb,hr⟩ := (h₁.and (h₂.and
    (((gt_mem_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin))).exists
  have h₃ : 0 < r := hr
  have h₄ : r ∈ Set.Icc (0:ℝ) (1/2) := ⟨h₃.le,le_of_lt hb⟩
  refine ⟨trial h₄,admissible h₄,lt_of_lt_of_le ?_ (certificate h₄ ha
    (by positivity) (by linarith))⟩
  rw [show 2*(d/2)=d by ring]
  positivity

theorem concrete :
    1/10^9 < Statement.J prior (W (1/2)) (63/32) (trial (r:=1/1000) (by constructor <;> norm_num)) := by
  refine lt_of_lt_of_le ?_ (certificate _ (by constructor <;> norm_num)
    (by norm_num) (by norm_num))
  have h₁ := phi_hi (x:=1/2) (by norm_num)
  have h₂ := phi_lo (x:=(1/2)^2*(1-2*(2*(63/32)*(1/1000)))) (by norm_num)
  norm_num [margin,penalty] at h₁ h₂ ⊢
  linarith

end
end Selection.Dilute
