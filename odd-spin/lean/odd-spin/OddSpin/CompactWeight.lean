module
public import OddSpin.ThermalLimit
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A compact test for the Gaussian approximation
Write x = artanh(t)/2. Dividing a function of growth cosh x by
cosh(2x) gives a continuous test vanishing at both endpoints.
This converts the tilted moment estimates into a moving-test CLT. -/
open Real Heat Set
variable {ι : Type} {l : Filter ι} {C : ℝ} {f : ι → ℝ → ℝ} {g : ℝ → ℝ}

def window (g : ℝ → ℝ) (t : ℝ) :=
  if t ∈ Ioo (-1:ℝ) 1 then g (artanh t/2) / cosh (artanh t) else 0

def Moving (l : Filter ι) (f : ι → ℝ → ℝ) (g : ℝ → ℝ) :=
  ∀ x : ℝ, Tendsto (fun p : ι × ℝ => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x))

lemma window_bound (hc : 0 ≤ C) (h : ∀ x, |g x| ≤ C * cosh x) (t : ℝ) :
    |window g t| ≤ C * √(√(1 - t^2)) := by
  rw [window]
  split
  next ht =>
    let z := artanh t
    have hu : cosh (z/2) ≤ √(cosh z) := by
      nth_rw 2 [show z = 2*(z/2) by ring]
      rw [cosh_two_mul]
      exact (sqrt_sq (cosh_pos (z/2)).le).symm.trans_le (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    have hh : √(1 - t^2) = (cosh z)⁻¹ := by
      unfold z; rw [cosh_artanh ht,one_div,inv_inv]
    rw [abs_div,abs_of_pos (cosh_pos _),hh,sqrt_inv]
    refine (div_le_div_of_nonneg_right (h (z/2)) (cosh_pos _).le).trans ?_
    have hp := cosh_pos z
    have hs := sqrt_pos_of_pos hp
    have he := sq_sqrt hp.le
    apply (div_le_iff₀ hp).mpr
    apply (mul_le_mul_of_nonneg_left hu hc).trans
    apply le_of_eq
    field_simp
    rw [he]
  rw [abs_zero]
  positivity

lemma window_limit (hc : 0 ≤ C) (hb : ∀ᶠ i in l, ∀ x, |f i x| ≤ C*cosh x)
    (ht : Moving l f g) : Moving l (fun i => window (f i)) (window g) := by
  intro t
  by_cases hh : t ∈ Ioo (-1:ℝ) 1
  · have hd : 0 < 1-t := by linarith [hh.2]
    have hn : 0 < 1+t := by linarith [hh.1]
    have he : ContinuousAt artanh t := by
      exact (((continuousAt_const.add (continuousAt_id' t)).div
        (continuousAt_const.sub (continuousAt_id' t)) hd.ne').sqrt).log
        (sqrt_pos_of_pos (div_pos hn hd)).ne'
    have h₀ : Tendsto (fun p : ι × ℝ => artanh p.2) (l ×ˢ 𝓝 t) (𝓝 (artanh t)) :=
      he.tendsto.comp tendsto_snd
    have h₁ := (ht (artanh t/2)).comp (tendsto_fst.prodMk (h₀.div_const 2))
    rw [show window g t = g (artanh t/2) / cosh (artanh t) from ite_eq_left hh]
    refine (h₁.div ((continuous_cosh.tendsto _).comp h₀) (cosh_pos _).ne').congr' ?_
    filter_upwards [tendsto_snd.eventually (Ioo_mem_nhds hh.1 hh.2)] with p hp
    exact (ite_eq_left hp).symm
  have hn : 1 - t^2 ≤ 0 := by
    rcases not_and_or.mp hh with h|h
    · nlinarith [not_lt.mp h]
    nlinarith [not_lt.mp h]
  rw [show window g t = 0 from ite_eq_right hh]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hs : Tendsto (fun p : ι × ℝ => C*√(√(1-p.2^2))) (l ×ˢ 𝓝 t) (𝓝 0) := by
    have ha : Continuous (fun t : ℝ => C*√(√(1-t^2))) := by fun_prop
    have h := (ha.tendsto t).comp (tendsto_snd (f:=l))
    simpa [Real.sqrt_eq_zero_of_nonpos hn,Function.comp_def] using h
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hs
  filter_upwards [tendsto_fst.eventually hb] with p hp
  rw [dist_zero_right,Real.norm_eq_abs]
  exact window_bound hc hp _

lemma window_cont (hc : 0 ≤ C) (h : ∀ x, |g x| ≤ C*cosh x) (hg : Continuous g) :
    Continuous (window g) := by
  have h₁ := window_limit (l:=𝓝 (0:ℝ)) (f:=fun _ => g) (g:=g) hc
    (Eventually.of_forall fun _ => h) (fun x => (hg.tendsto x).comp tendsto_snd)
  exact continuous_iff_continuousAt.mpr fun t =>
    (h₁ t).comp (tendsto_const_nhds.prodMk tendsto_id)



lemma Moving.uniform (h : Moving l f g) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ Icc (-1:ℝ) 1, |f i t - g t| < ε := by
  let V := {p : ι × ℝ | |f p.1 p.2-g p.2| < ε}
  have hv : V ∈ l ×ˢ 𝓝ˢ (Icc (-1:ℝ) 1) := by
    refine isCompact_Icc.mem_prod_nhdsSet_of_forall (fun t _ => ?_)
    have ha := ((h t).sub ((hg.tendsto t).comp tendsto_snd)).abs
    rw [sub_self,abs_zero] at ha
    exact ha.eventually (gt_mem_nhds hε)
  obtain ⟨U,hu,W,hw,huw⟩ := mem_prod_iff.mp hv
  exact Eventually.mono hu (fun i hi t ht => huw (show (i,t) ∈ U ×ˢ W from
    ⟨hi,mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hw _ ht)⟩))

def basis (p : Polynomial ℝ) (z : ℝ) := cosh z * p.eval (tanh z)

lemma window_error {p : Polynomial ℝ} {ε : ℝ}
    (h : ∀ t ∈ Icc (-1:ℝ) 1, |window g t - p.eval t| ≤ ε) (x : ℝ) :
    |g (x/2) - basis p x| ≤ ε * cosh x := by
  have hh : tanh x ∈ Ioo (-1:ℝ) 1 := abs_lt.mp (abs_tanh_lt_one _)
  have he := h _ (Ioo_subset_Icc_self hh)
  rw [window,ite_eq_left hh,artanh_tanh,div_sub' (cosh_pos _).ne',abs_div,
    abs_of_pos (cosh_pos x),div_le_iff₀ (cosh_pos _)] at he
  exact he

theorem Moving.approximate (hf : Moving l f g) (hg : Continuous g) (hc : 0≤C)
    (hb : ∀ᶠ i in l, ∀ x, |f i x| ≤ C*cosh x) (hb' : ∀ x, |g x| ≤ C*cosh x)
    {ε : ℝ} (hε : 0<ε) :
    ∃ p : Polynomial ℝ, (∀ x, |g (x/2) - basis p x| ≤ ε*cosh x) ∧
      ∀ᶠ i in l, ∀ x, |f i (x/2)-basis p x| ≤ ε*cosh x := by
  have hw := window_cont hc hb' hg
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn _ _ _ hw.continuousOn _ (half_pos hε)
  have hh (t) (ht : t ∈ Icc (-1:ℝ) 1) : |window g t-p.eval t| ≤ ε/2 :=
    (abs_sub_comm ..).trans_le (hp _ ht).le
  refine ⟨p,window_error fun t ht => (hh t ht).trans (half_le_self hε.le),?_⟩
  filter_upwards [(window_limit hc hb hf).uniform hw (half_pos hε)] with i hi
  refine window_error fun t ht => ?_
  exact (abs_sub_le _ (window g t) _).trans
    ((add_le_add (hi _ ht).le (hh _ ht)).trans_eq (add_halves ε))

end
end OddSpin.Layer
