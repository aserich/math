module
public import Bethe.Quantize

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W δ ε : ℝ} {d : ℕ} {Q : Palette} {x y : T.V → ℝ}


theorem value_snap (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (hε : 0 < ε)
    (hs : Scale c W (ε/(d+1)) δ) (hm : Q.Mesh W δ)
    (hx : T.Trial c x) (hy : T.Trial c y) (hxy : ∀ v, |x v - y v| < δ) :
    |T.value c x - (T.snap hm).value c y| ≤ ε := by
  have hy' : (T.snap hm).Trial c y := ⟨hy.meas,hy.ok⟩
  have hd' : (T.snap hm).Cap d := hd
  have hyi : Integrable ((T.snap hm).utility c y) T.μ :=
    hy'.utility_int hc (T.snap_bounded hm) hd'.finite
  let z := ε/((d:ℝ)+1)
  have hz : 0 < z := by unfold z; positivity
  have hu (v : T.V) : |T.utility c x v - (T.snap hm).utility c y v| ≤ ε := by
    have hl (i : ℕ) : |T.edge c x v i - (T.snap hm).edge c y v i| ≤ z :=
      hs.edge ⟨T.hw _ _,hW.2.2 v i⟩ (hm.bounds _) (hx.unit hc v) (hy.unit hc v)
        (hx.unit hc _) (hy.unit hc _) (hm.near _ ⟨T.hw _ _,hW.2.2 v i⟩) (hxy v) (hxy _)
    have hg : |T.star (T.edge c x) v - (T.snap hm).star ((T.snap hm).edge c y) v| ≤ d*z := by
      change |(∑ i ∈ T.ports v, T.edge c x v i) - (∑ i ∈ T.ports v, (T.snap hm).edge c y v i)| ≤ _
      rw [← sum_sub_distrib]
      refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => hl i)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd v) hz.le
    have hv : |T.vertex c x v - (T.snap hm).vertex c y v| ≤ z :=
      hs.vertex ⟨T.hb _,hW.2.1 v⟩ (hm.bounds _) (hx.unit hc v) (hy.unit hc v)
        (hm.near _ ⟨T.hb _,hW.2.1 v⟩) (hxy v)
    have he : ((d:ℝ)+1)*z = ε := mul_div_cancel₀ _ (by positivity)
    unfold utility
    rw [add_sub_add_comm,← sub_div]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith! only [he,hv,hg,abs_nonneg (T.star (T.edge c x) v - (T.snap hm).star ((T.snap hm).edge c y) v)]
  have h := norm_integral_le_of_norm_le_const (μ:=T.μ)
    (f:=fun v => T.utility c x v - (T.snap hm).utility c y v)
    (Eventually.of_forall fun v => (Real.norm_eq_abs _).trans_le (hu v))
  rw [integral_sub (hx.utility_int hc hW hd.finite) hyi,probReal_univ,mul_one,Real.norm_eq_abs] at h
  exact h

structure Scheme (c W : ℝ) (d : ℕ) (ε : ℝ) where
  δ : ℝ
  level : Scale c W (ε/(d+1)) δ
  A : Actions c
  f : ℝ → A.X
  meas : Measurable f
  near : ∀ x, Allowed c x → |x-A.label (f x)| < δ
  N : ℕ
  pos : 0 < N
  enough : (Fintype.card A.X:ℝ) * (2*A.bound d W)^2 ≤ N*ε^2

theorem scheme_exists (hc : 0 < c) (W : ℝ) (d : ℕ) (hε : 0 < ε) :
    Nonempty (Scheme c W d ε) := by
  obtain ⟨δ,hs⟩ := scale hc W (show 0 < ε/((d:ℝ)+1) by positivity)
  obtain ⟨A,f,hf,hu⟩ := Actions.net hc hs.pos
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card A.X:ℝ) * (2*A.bound d W)^2 / ε^2)
  have hn : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  exact ⟨δ,hs,A,f,hf,hu,N,by exact_mod_cast hn, ((div_lt_iff₀ (by positivity)).mp hN).le⟩

namespace Scheme
variable (D : Scheme c W d ε) (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d) (hε : 0 < ε)
    (hm : Q.Mesh W D.δ)
include hc hW hd hε hm

theorem score :
    |T.best c - D.A.avg (T.snap hm) D.N| ≤ 2*ε := by
  have hW' := T.snap_bounded hm
  have he := snap_exact hW hm
  have hd' : (T.snap hm).Cap d := hd
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    apply best_le hc
    intro x hx
    have hf := D.meas.comp hx.meas
    have hy := D.A.label_trial hf
    have hb := (abs_le.mp (value_snap hc hW hd hε D.level hm hx hy
      (fun v => D.near _ (hx.ok v)))).2
    have hv := D.A.value_avg hc hW' hd' he D.pos hε D.enough (x:=D.f ∘ x) hf
    linarith! only [hb,hv]
  rw [sub_le_iff_le_add]
  apply D.A.avg_le hc hW' hd' he D.pos
  intro x hx
  have hy : T.Trial c (D.A.label ∘ x) := D.A.label_trial (T:=T) hx.m
  have hb := (abs_le.mp (value_snap hc hW hd hε D.level hm hy hy
    (fun v => by rw [sub_self,abs_zero];exact D.level.pos))).1
  linarith! only [hb,hy.le hc hW hd.finite,hε]

theorem local_trial : ∃ x, T.Trial c x ∧ T.Known Q.toPaint D.N x ∧ T.best c - 4*ε < T.value c x := by
  have hd' : (T.snap hm).Cap d := hd
  have hb := (abs_le.mp (D.score hc hW hd hε hm)).2
  obtain ⟨x,hx,hl⟩ := D.A.avg_local hc (T.snap_bounded hm) hd' (snap_exact hW hm)
    D.pos (L:=T.best c - 3*ε) (by linarith! only [hb,hε])
  have hy : T.Trial c (D.A.label ∘ x) := D.A.label_trial (T:=T) hx.m
  refine ⟨_,hy,fun v u hh => congrArg D.A.label (hx _ _ ?_),?_⟩
  · rwa [snap_code hW hm,snap_code hW hm]
  have hh := (abs_le.mp (value_snap hc hW hd hε D.level hm hy hy
    (fun v => by rw [sub_self,abs_zero];exact D.level.pos))).1
  linarith! only [hh,hl]

end Scheme
end
end Bethe.Tree
