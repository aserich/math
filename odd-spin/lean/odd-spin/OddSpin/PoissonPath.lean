module
public import OddSpin.JumpEstimate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
namespace OddSpin.Join
noncomputable section
variable {F G : Counts → ℝ} {B : ℝ} {r s : Rates} {d e : ℝ≥0} {p : Counts}


/-! # Differentiating the Poisson interpolation -/
variable {s t u : ℝ}

def curve (d e : ℝ≥0) (F : Counts → ℝ) (s : ℝ) := pressure F (cutRate d e s)

lemma Lips.local (h : Lips B F) (d e : ℝ≥0) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t)
    (hu : u=s ∨ u=t) :
    |curve d e F t - curve d e F s - (t-s)*drift d e F u| ≤
    (4*B*((d:ℝ)+e)^2)*(t-s)^2 := by
  let r : Rates := (d*(1-t).toNNReal,e*s.toNNReal)
  have hd := h.one_left r (d*(t-s).toNNReal)
  have he := h.one_right r (e*(t-s).toNNReal)
  have ha : r + (d*(t-s).toNNReal,0) = cutRate d e s := cut_left d e hst ht
  have hb : r + (0,e*(t-s).toNNReal) = cutRate d e t := cut_right d e hst hs
  rw [ha,NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr hst)] at hd
  rw [hb,NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr hst)] at he
  have hB := h.pos
  have hj (p : Counts) (hp : size p=1) :
      |pressure (jump p F) (cutRate d e u) - pressure (jump p F) r| ≤
        2*B * (((d:ℝ)+e)*(t-s)) := by
    have hg := bounded_lips (h.jump_bound hp)
    rcases hu with rfl | rfl
    · rw [←ha]
      apply (hg.close _ _).trans
      simp only [NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr hst),
        NNReal.coe_zero,add_zero]
      gcongr
      simp
    · rw [←hb]
      apply (hg.close _ _).trans
      simp only [NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr hst),
        NNReal.coe_zero,zero_add]
      gcongr
      simp
  have h₁ := mul_le_mul_of_nonneg_left (hj left (by simp [left,size]))
    (mul_nonneg d.coe_nonneg (sub_nonneg.mpr hst))
  have h₂ := mul_le_mul_of_nonneg_left (hj right (by simp [right,size]))
    (mul_nonneg e.coe_nonneg (sub_nonneg.mpr hst))
  rw [←abs_of_nonneg (mul_nonneg d.coe_nonneg (sub_nonneg.mpr hst)),←abs_mul,abs_of_nonneg (mul_nonneg d.coe_nonneg (sub_nonneg.mpr hst))] at h₁
  rw [←abs_of_nonneg (mul_nonneg e.coe_nonneg (sub_nonneg.mpr hst)),←abs_mul,abs_of_nonneg (mul_nonneg e.coe_nonneg (sub_nonneg.mpr hst))] at h₂
  have hn : 0 ≤ B*(d:ℝ)*e*(t-s)^2 := by positivity
  unfold curve drift
  rw [abs_le] at hd he h₁ h₂ ⊢
  constructor <;> linarith only [hd,he,h₁,h₂,hn]

lemma quadratic {g : ℝ → ℝ} {I : Set ℝ} {t v C : ℝ}
    (h : ∀ s ∈ I, |g s - g t - (s-t)*v| ≤ C * (s-t)^2) :
    HasDerivWithinAt g v I t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have tend : Tendsto (fun s => C*|s-t|) (𝓝[I] t) (𝓝 0) := by
    simpa using (((tendsto_nhdsWithin_of_tendsto_nhds (s:=I) (tendsto_id (x:=𝓝 t))).sub_const t).abs.const_mul C)
  filter_upwards [self_mem_nhdsWithin,tend.eventually (gt_mem_nhds hε)] with s hs ha
  simp only [Real.norm_eq_abs,smul_eq_mul]
  exact (h s hs).trans (by simpa [mul_assoc,←sq] using
    mul_le_mul_of_nonneg_right (le_of_lt ha) (abs_nonneg (s-t)))

lemma Lips.deriv (h : Lips B F) (d e : ℝ≥0) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (curve d e F) (drift d e F t) (Icc 0 1) t := by
  refine quadratic (C:=4*B*((d:ℝ)+e)^2) ?_
  intro s hs
  rcases le_total t s with hst|hst
  · exact h.local d e ht.1 hs.2 hst (.inl rfl)
  · rw [←abs_neg,show -(curve d e F s - curve d e F t - (s-t)*drift d e F t) =
        curve d e F t - curve d e F s - (t-s)*drift d e F t by ring,sub_sq_comm]
    exact h.local d e hs.1 ht.2 hst (.inr rfl)

lemma Lips.mvt (h : Lips B F) (d e : ℝ≥0) :
    ∃ t ∈ Ioo (0:ℝ) 1, pressure F (0,e) - pressure F (d,0) =
      pressure (fun n => (e:ℝ)*jump right F n - (d:ℝ)*jump left F n) (cutRate d e t) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (curve d e F) (drift d e F)
    zero_lt_one (fun _ hi => (h.deriv d e hi).continuousWithinAt)
    (fun s hi => (h.deriv d e (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2))
  refine ⟨t,ht,?_⟩
  unfold pressure
  rw [integral_sub ((h.jump_int (cutRate d e t) right).const_mul (e:ℝ))
    ((h.jump_int _ left).const_mul (d:ℝ)), integral_const_mul,integral_const_mul]
  change _ = drift d e F t
  rw [he]
  simp [curve,cutRate,pressure]


end
end OddSpin.Join
