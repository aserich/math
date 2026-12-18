module
public import Selection.BinaryKernel
public import Optimizers.Exchange

/-! Reflection of a binary trial and separation on a prescribed-mean slice. -/
@[expose] public section
open Real Finset Filter Topology Selection Selection.Optimizers
noncomputable section
namespace Sparse.Binary
variable {μ ν ρ τ : Trial Bool} {c δ z r : ℝ} {p : Law}

def flip : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
def reflect (μ : Trial Bool) := rotated μ flip

theorem flip_mean (x : Law) : mean (x.image flip) = -mean x := by
  rw [mean,image_value,image_value]
  change x false - x true = -(x true - x false)
  ring

theorem reflect_eval (μ : Trial Bool) {f : Law → ℝ} (hf : Continuous f) :
    av (reflect μ) f = av μ (fun x => f (x.image flip)) :=
  rotated_average μ flip hf

theorem kernel_reflect (c δ : ℝ) (μ ν : Trial Bool) :
    kernel c δ (reflect μ) ν = kernel c (-δ) μ ν := by
  rw [kernel,reflect_eval _ (K_avg _ _ _),kernel]
  exact congrArg (av μ) (funext fun x => congrArg (av ν) (funext fun y => by
    simp only [K,flip_mean,mul_neg,neg_mul]))

theorem reflect_chord (p : Law) (μ ν : Trial Bool) (s : ℝ) :
    reflect (chord p μ ν s) = chord p (reflect μ) (reflect ν) s := by
  refine av_ext fun f hf => ?_
  rw [reflect_eval _ hf,chord_eval _ _ _ _ (f:=fun x => f (x.image flip)) (hf.comp (Selection.Dist.image_ct flip)),
    chord_eval _ _ _ _ hf,reflect_eval _ hf,reflect_eval _ hf]

theorem maximal_symmetric_fixed {L : Rate Bool} {t b : ℝ} (l : Valid L b)
    (hw : ∀ i, link c δ i ∈ Set.Icc 0 b) (ht : 0 < t)
    (hδ : |δ| < c) (hd : δ ≠ 0) (hm : Bary p μ) (hs : reflect μ = μ)
    (hr : reflect (response p (link c δ) t L μ) = response p (link c δ) t L μ)
    (hmax : ∀ ξ, Bary p ξ → reflect ξ = ξ → value p (link c δ) t L ξ ≤
      value p (link c δ) t L μ) : response p (link c δ) t L μ = μ := by
  let β := response p (link c δ) t L μ
  have hb : Bary p β := response_bary l hw ht.le p μ
  have hdv : t * secondVariation (link c δ) μ β ≤ 0 := by
    refine le_of_tendsto (bethe_direction l hw ht.le p μ β) ?_
    filter_upwards [near01] with s h
    rw [chord_zero p μ β clip01_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ h.1.le
    refine sub_nonpos.mpr (hmax _ (chord_bary hm hb _) ?_)
    rw [reflect_chord,hs,show reflect β = β from hr]
  by_contra hn
  rw [second_eq] at hdv
  have hpos : 0 < quadratic c δ μ β := by
    rcases lt_or_gt_of_ne hd with h|h
    · exact quadratic_strict hδ h hm hb hn
    have hh := quadratic_strict (δ:=-δ) (by rwa [abs_neg]) (neg_neg_of_pos h) hm hb hn
    unfold quadratic at *
    simpa only [← kernel_reflect c δ,hs,show reflect β = β from hr] using hh
  exact not_lt.mpr hdv (mul_pos ht (mul_pos two_pos hpos))

theorem atom_bary (hm : Bary p μ) (h : ¬ ∀ i, 0 < p i) : μ = pureLaw p := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hi0 := le_antisymm (not_lt.mp hi) (p.nn i)
  apply Eq.symm
  apply hm.bottom.eq_of_moment
  apply le_antisymm (hm.bottom _ c_normSq)
  have he : normSq p = 1 := by
    rw [normSq,Fintype.sum_bool]
    cases i <;> nlinarith [one p]
  rw [av_pure,he]
  refine (av_mono μ c_normSq.ct (continuous_const (y:=(1:ℝ))) (fun x => ?_)).trans_eq (av_const μ _)
  rw [normSq,Fintype.sum_bool]
  nlinarith [one x,x.nn false,x.nn true,mul_nonneg (x.nn true) (x.nn false)]

set_option linter.deprecated false in
theorem reflected_center (h : ∀ i, 0 < p i) :
    ∃ (q : Law) (r : ℝ), 0 < r ∧ r < 1 ∧ ∀ ξ : Trial Bool, Bary p ξ →
      Bary p (chord p (pureLaw q) (reflect ξ) r) := by
  let r := min (p true) (p false) / 2
  have hr : 0 < r := half_pos (lt_min (h _) (h _))
  have hr1 : r < 1 := by
    unfold r
    linarith [min_le_left (p true) (p false),one p,h false]
  let q := fun i : Bool => (p i - r * p (!i)) / (1-r)
  have hq : q ∈ stdSimplex ℝ Bool := by
    refine ⟨fun i => div_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr hr1.le),?_⟩
    · have hp : p (!i) ≤ 1 := by simp
      refine (mul_le_of_le_one_right hr.le hp).trans ?_
      unfold r
      cases i <;> linarith [min_le_left (p true) (p false),min_le_right (p true) (p false),h true,h false]
    rw [Fintype.sum_bool]
    simp only [q,Bool.not_true,Bool.not_false]
    rw [← add_div,div_eq_iff (sub_pos.mpr hr1).ne']
    linear_combination (1-r) * one p
  refine ⟨⟨q,hq⟩,r,hr,hr1,?_⟩
  intro ξ hb i
  rw [chord_eval _ _ _ _ (Selection.Dist.continuous_apply i),clip01_eq ⟨hr.le,hr1.le⟩,
    av_pure,reflect_eval _ (Selection.Dist.continuous_apply i)]
  simp only [image_value,hb _]
  change (1-r)*q i + r * p (!i) = p i
  unfold q
  rw [mul_div_cancel₀ _ (sub_pos.mpr hr1).ne',sub_add_cancel]

/-- Every mean-preserving direction can be used, including differences of
two separately recentered reflected laws. No two-sided variation of an
individual boundary atom is required. -/
theorem directional_ext (hδ : |δ| < c) (hd : δ ≠ 0) (hm : Bary p μ) (hn : Bary p ν)
    (h : ∀ ρ, Bary p ρ → kernel c δ ρ ν - kernel c δ ρ μ =
      kernel c δ μ ν - kernel c δ μ μ) : ν = μ := by
  by_cases hp : ∀ i, 0 < p i
  · by_contra hne
    rcases lt_or_gt_of_ne hd with hneg|hpos
    · have hh := quadratic_strict hδ hneg hm hn hne
      unfold quadratic at hh
      linarith [h ν hn]
    obtain ⟨q,s,hs,h1,hq⟩ := reflected_center hp
    have he := (h _ (hq ν hn)).trans (h _ (hq μ hm)).symm
    simp only [kernel_chord,kernel_reflect,clip01_eq ⟨hs.le,h1.le⟩] at he
    have hh := quadratic_strict (δ:=-δ) (by rwa [abs_neg]) (neg_neg_of_pos hpos) hm hn hne
    have hz := mul_pos hs hh
    unfold quadratic at hz
    linarith
  exact (atom_bary hn hp).trans (atom_bary hm hp).symm
