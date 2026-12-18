module
public import Bethe.Boost

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W δ ε a L : ℝ} {d r s k i : ℕ} {P : Paint} {Q : Palette} {T : Tree}
    {x : T.V → ℝ} (R : Boost W δ)


theorem boost_value (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (hε : 0 < ε)
    (hs : Scale c (W+1) (ε/(d+1)) a) (ha : δ ≤ a) (hδ : δ ≤ 1) (hx : T.Trial c x) :
    |T.value c x - (T.boost R).value c x| ≤ ε := by
  have ht := boost_bounded R hW hδ
  have hw := hW.up (show W ≤ W+1 by linarith)
  have hy : (T.boost R).Trial c x := ⟨hx.meas,hx.ok⟩
  have hd' : (T.boost R).Cap d := hd
  have hyi : Integrable ((T.boost R).utility c x) T.μ := hy.utility_int hc ht hd'.finite
  let z := ε/((d:ℝ)+1)
  have hz : 0 < z := by unfold z; positivity
  have hm (y : ℝ) (hh : y ∈ Set.Icc (0:ℝ) W) : |y-R.f y| < a := by
    obtain ⟨hl,hu⟩ := R.close y hh
    rw [abs_of_nonpos (sub_nonpos.mpr hl)];linarith
  have hxy (v : T.V) : |x v-x v| < a := by simpa using hs.pos
  have hu (v : T.V) : |T.utility c x v - (T.boost R).utility c x v| ≤ ε := by
    have hl (i : ℕ) : |T.edge c x v i - (T.boost R).edge c x v i| ≤ z :=
      hs.edge ⟨T.hw _ _,hw.2.2 v i⟩ ⟨(T.boost R).hw _ _,ht.2.2 v i⟩
        (hx.unit hc v) (hx.unit hc v) (hx.unit hc _) (hx.unit hc _)
        (hm _ ⟨T.hw _ _,hW.2.2 v i⟩) (hxy v) (hxy _)
    have hg : |T.star (T.edge c x) v - (T.boost R).star ((T.boost R).edge c x) v| ≤ d*z := by
      change |(∑ i ∈ T.ports v, T.edge c x v i) - (∑ i ∈ T.ports v, (T.boost R).edge c x v i)| ≤ _
      rw [← sum_sub_distrib]
      refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => hl i)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd v) hz.le
    have hv : |T.vertex c x v - (T.boost R).vertex c x v| ≤ z :=
      hs.vertex ⟨T.hb _,hw.2.1 v⟩ ⟨(T.boost R).hb _,ht.2.1 v⟩ (hx.unit hc v) (hx.unit hc v)
        (hm _ ⟨T.hb _,hW.2.1 v⟩) (hxy v)
    have he : ((d:ℝ)+1)*z = ε := mul_div_cancel₀ _ (by positivity)
    unfold utility
    rw [add_sub_add_comm,← sub_div]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith! only [he,hv,hg,abs_nonneg (T.star (T.edge c x) v - (T.boost R).star ((T.boost R).edge c x) v)]
  have h := norm_integral_le_of_norm_le_const (μ:=T.μ)
    (f:=fun v => T.utility c x v - (T.boost R).utility c x v)
    (Eventually.of_forall fun v => (Real.norm_eq_abs _).trans_le (hu v))
  rw [integral_sub (hx.utility_int hc hW hd.finite) hyi,probReal_univ,mul_one,Real.norm_eq_abs] at h
  exact h

theorem boost_best (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (hε : 0 < ε)
    (hs : Scale c (W+1) (ε/(d+1)) a) (ha : δ ≤ a) (hδ : δ ≤ 1) :
    |T.bethe c - (T.boost R).bethe c| ≤ ε := by
  have ht := boost_bounded R hW hδ
  have hd' : (T.boost R).Cap d := hd
  rw [bethe_eq hc hW,bethe_eq hc ht,optimum_best hc hW hd.finite,optimum_best hc ht hd'.finite]
  have h₁ : T.best c ≤ (T.boost R).best c + ε := by
    apply best_le hc
    intro x hx
    have hy : (T.boost R).Trial c x := ⟨hx.meas,hx.ok⟩
    linarith only [hy.le hc ht hd'.finite,(abs_le.mp (boost_value R hc hW hd hε hs ha hδ hx)).2]
  have h₂ : (T.boost R).best c ≤ T.best c + ε := by
    apply best_le hc
    intro x hx
    have hy : T.Trial c x := ⟨hx.meas,hx.ok⟩
    linarith only [hy.le hc hW hd.finite,(abs_le.mp (boost_value R hc hW hd hε hs ha hδ hy)).1]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem round_for (P : Paint) (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (hε : 0 < ε)
    (ha : 0 < a) :
    ∃ (δ : ℝ) (R : Boost W δ) (A : Paint) (Q : Palette) (L : ℝ), 0 < δ ∧ δ ≤ a ∧
      (∀ x ∈ Set.Icc (0:ℝ) W, A.mark (R.f x) = P.mark x) ∧ Q.eval 0 = 0 ∧
      (T.boost R).Box Q d (W+1) L ∧ |T.bethe c - (T.boost R).bethe c| ≤ ε := by
  obtain ⟨s,hs⟩ := scale hc (W+1) (show 0 < ε/((d:ℝ)+1) by positivity)
  let δ := min a (min s 1)
  have ht := hs.pos
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨R,A,he⟩ := boost_exists P hW.1 hδ
  have hh : δ ≤ s ∧ δ ≤ 1 := le_min_iff.mp (min_le_right _ _)
  obtain ⟨Q,L,h0,hq⟩ := boost_box R hW hd hh.2
  exact ⟨δ,R,A,Q,L,hδ,min_le_left _ _,he,h0,hq,boost_best R hc hW hd hε hs hh.1 hh.2⟩

end
end Bethe.Tree
