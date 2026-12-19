module

public import OddSpin.HjBarrier

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

open Set
variable {Q : Type*} [TopologicalSpace Q]
variable {b t η τ : ℝ} {D : Projection Q} {f : ℝ → Q → ℝ}

theorem localize (hb : Small b) (hf : Subsolution b D f)
    (A : Coeff) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (he : 0 < η) :
    ∃ B R : ℝ, B < 2 ∧ ∀ t : ℝ, 0 ≤ t → t < 2 → ∀ q,
      0 < shiftedDiff D f A b η τ (t,q) → t < B ∧ D.size q < R := by
  obtain ⟨L,hL,hF⟩ := hf.growth
  let R := (L+|A.k|)/η
  have hL' : 0 < L := by linarith
  have hR : 0 < R := by unfold R;positivity
  let C := L*R+|A.k|
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2-η/C,R,by linarith [div_pos he hC],?_⟩
  intro t h0 ht q hp
  have h1 := hF (τ+t) (by linarith) (by linarith) q
  have h2 := layer_lower hb A D q h0
  have h3 := D.large q
  have hs : 0 < D.size q := by linarith
  have h4 : 0 < η/(2-t) := div_pos he (by linarith)
  change 0 < f (τ+t) q - (A.layer b t (D.x q) (D.y q) (D.z q) +
    η*exp (64*t)*(D.size q)^2 + η/(2-t)) at hp
  have h5 : η*(D.size q)^2+η/(2-t) < L*D.size q+|A.k| := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (by linarith : 0 ≤ 64*t))
        he.le) (sq_nonneg (D.size q))
    linarith [neg_le_abs A.k]
  have hq : D.size q < R := by
    apply (lt_div_iff₀ he).mpr
    apply lt_of_mul_lt_mul_left _ hs.le
    linarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg A.k)]
  refine ⟨?_,hq⟩
  have hu : η/(2-t) < C := by
    unfold C
    linarith [mul_le_mul_of_nonneg_left hq.le hL'.le,mul_nonneg he.le (sq_nonneg (D.size q))]
  have hh : η/C < 2-t := by
    rw [div_lt_iff₀ (by linarith : 0 < 2-t)] at hu
    rw [div_lt_iff₀ hC]; linarith
  linarith

theorem penalized (hb : Small b) (hf : Subsolution b D f)
    (A : Coeff) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (he : 0 < η)
    (he' : η*exp 128 ≤ 1)
    (hinit : ∀ q, f τ q ≤ A.layer b 0 (D.x q) (D.y q) (D.z q))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 2) (q : Q) :
    shiftedDiff D f A b η τ (t,q) ≤ 0 := by
  by_contra! h
  obtain ⟨B,R,hB,hloc⟩ := localize hb hf A hτ hτ' he
  let G := shiftedDiff D f A b η τ
  let T := Icc 0 B ×ˢ {q | D.size q ≤ R}
  have hpt : (t,q) ∈ T := ⟨⟨ht,(hloc t ht ht' q h).1.le⟩,(hloc t ht ht' q h).2.le⟩
  have hcomp : IsCompact T := isCompact_Icc.prod (D.compact R)
  have hc : ContinuousOn G T := by
    intro w hw
    have hu : w.1 < 2 := lt_of_le_of_lt hw.1.2 hB
    have h1 : Continuous (fun w : ℝ × Q => f (τ+w.1) w.2) :=
      hf.cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
    have h2 : Continuous (fun w : ℝ × Q => (w.1,D.x w.2,D.y w.2,D.z w.2)) :=
      continuous_fst.prodMk ((D.xc.comp continuous_snd).prodMk
        ((D.yc.comp continuous_snd).prodMk (D.zc.comp continuous_snd)))
    exact (h1.continuousAt.sub
      ((A.ctest b η (D.x w.2) (D.y w.2) (D.z w.2) w.1 hu).continuousAt.comp (f:=fun w : ℝ × Q => (w.1,D.x w.2,D.y w.2,D.z w.2)) (x:=w)
         (h2.continuousAt (x:=w)))).continuousWithinAt
  obtain ⟨⟨s,p⟩,hp,hmax⟩ := hcomp.exists_isMaxOn ⟨(t,q),hpt⟩ hc
  have hpos : 0 < G (s,p) := h.trans_le (hmax hpt)
  have hs : s < 2 := lt_of_le_of_lt hp.1.2 hB
  have hn : 0 < s := by
    have hs0 : 0 ≤ s := hp.1.1
    by_contra! hneg
    have hz : s=0 := by linarith
    subst s
    change 0 < f (τ+0) p - (A.layer b 0 (D.x p) (D.y p) (D.z p) +
      η*exp (64*0)*(D.size p)^2 + η/(2-0)) at hpos
    rw [add_zero] at hpos
    apply (sub_nonpos.mpr _).not_gt hpos
    exact ((hinit p).trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by rw [sub_zero];positivity))
  obtain ⟨h0,h1⟩ := hloc s hn.le hs p hpos
  have hnh : T ∈ 𝓝 (s,p) := by
    refine prod_mem_nhds (Icc_mem_nhds hn h0) ?_
    apply Filter.mem_of_superset ((isOpen_lt D.csize continuous_const).mem_nhds h1)
    exact fun _ h => le_of_lt h
  exact no_local hb hf A hτ hn hs p he he' (hmax.isLocalMax hnh)

theorem evolve (hb : Small b) (hf : Subsolution b D f)
    (A : Coeff) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hinit : ∀ q, f τ q ≤ A.layer b 0 (D.x q) (D.y q) (D.z q))
    (ht : 0 ≤ t) (ht' : t ≤ 1) (q : Q) :
    f (τ+t) q ≤ A.layer b t (D.x q) (D.y q) (D.z q) := by
  by_contra! h
  let L := A.layer b t (D.x q) (D.y q) (D.z q)
  let C := exp (64*t)*(D.size q)^2+1/(2-t)
  have hc : 0 < C := by
    unfold C
    have : 0 < 2-t := by linarith
    positivity
  let a := (f (τ+t) q - L) / (2*C)
  have ha : 0 < a := div_pos (sub_pos.mpr h) (by positivity)
  let η := min a (1/exp 128)
  have he : 0 < η := lt_min ha (by positivity)
  have hu := (le_div_iff₀ (exp_pos 128)).mp (min_le_right a (1/exp 128))
  have hh := penalized hb hf A hτ hτ' he hu hinit ht (by linarith) q
  have hlo := (le_div_iff₀ (show 0 < 2*C by positivity)).mp
    (show η ≤ a from min_le_left _ _)
  change f (τ+t) q - (L + η*exp (64*t)*(D.size q)^2 + η/(2-t)) ≤ 0 at hh
  unfold C at hlo
  change L < f (τ+t) q at h
  simp only [div_eq_mul_inv] at hlo hh
  linarith

end
end OddSpin.HJ

