module

public import OddSpin.Barrier

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! # A sufficient condition for strict support and replicon stability -/

structure Reference (k : ℕ) where
  m : Coeff
  q : ℝ
  v : ℝ
  c : ℝ
  hm : m.val ∈ Ioo (0:ℝ) 1
  hq : q ∈ Ioo (0:ℝ) 1
  hv : 0 < v
  hc : 0 < c
  cut : c*q^k = v
  tilt : gaussianMoment m.val v 1 = q
  stable : Moment.Stable (k+1) c q m.val v
  contact : wall k c m v q = 0
  strict : ∀ y ∈ Ioc (0:ℝ) 1, y ≠ q → wall k c m v y < 0

variable {k : ℕ} {m : Coeff} {v c q M d : ℝ}

lemma stable_of_positive (hk : 2 ≤ k) (hq : 0 < q) (hv : 0 < v) (cut : c*q^k = v)
    (h : gamma m v v = q) (hn : 0 < testN k m v v) :
    Moment.Stable (k+1) c q m.val v := by
  unfold Moment.Stable Moment.slope
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,show k+1-2=k-1 by omega]
  rw [testN,h,curv_cut _ hv.le] at hn
  have he : c*((k:ℝ)*q^(k-1))*atMoment m v*q = (k:ℝ)*v*atMoment m v := by
    have hp : c*(q^(k-1)*q) = v := by
      rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ k by omega),cut]
    linarith only [congrArg (fun z => k*z*atMoment m v) hp]
  apply lt_of_mul_lt_mul_right _ hq.le
  rw [he]
  linarith

lemma positive_cut_bound (hk : 2 ≤ k) (hc : 0 < c) (hM : c ≤ M)
    {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) (h : y ≤ c*y^k) : 1/M ≤ c*y^k := by
  have hp : 0 < y := hy.1
  have h' := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hy.2 hk) hc.le)
  have h₁ : 1 ≤ c*y := le_of_mul_le_mul_right (by linarith) hp
  apply le_trans _ h
  rw [div_le_iff₀ (hc.trans_le hM)]
  nlinarith

theorem stable_reference (hk : 2 ≤ k) (hm : m.val ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (hv : 0 < v) (hc : 0 < c)
    (cut : c*q^k = v) (h : gamma m v v = q) (ha : testA k m v v = 0)
    (hM : c ≤ M) (hd : d < v)
    (hn : ∀ t ∈ Icc d M, 0 < testN k m v t)
    (hb : ∀ t ∈ Icc (1/M) d, testA k m v t < 0) :
    Nonempty (Reference k) := by
  have hp : 0 < k := by omega
  have hq₀ : 0 < q := hq.1
  have h' : gamma m v (c*q^k) = q := by rw [cut,h]
  have he : frac k c m v q = 1 := by rw [frac,h',div_self hq₀.ne']
  have hx : wall k c m v q = 0 := by rw [wall_stationary m h',cut,ha]
  have hvM : v ≤ M := by
    rw [← cut]; exact (mul_le_of_le_one_right hc.le (pow_le_one₀ hq₀.le hq.2.le)).trans hM
  refine ⟨m,q,v,c,hm,hq,hv,hc,cut,(gamma_cut _ hv.le).symm.trans h,
    stable_of_positive hk hq₀ hv cut h (hn v ⟨hd.le,hvM⟩),hx,?_⟩
  intro y hy hne
  rcases lt_or_gt_of_ne hne with hyq|hqy
  · by_contra! hbad
    have hz : wall k c m v 0 = 0 := by simp [wall,total,zero_pow hp.ne']
    obtain ⟨x,hx',hw,hmax⟩ :=
      interior_peak (wall_cont m k c v) hz hx ⟨hy.1,hyq⟩ hbad
    have hx₀ : 0 < x := hx'.1
    have hs : gamma m v (c*x^k) = x := sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero
      (by positivity : c*k*x^(k-1) ≠ 0)
      (hmax.hasDerivAt_eq_zero (wall_deriv m k c v x)))
    have htx : x ≤ c*x^k := hs.symm.trans_le (gamma_le m hv.le (show 0 ≤ c*x^k by positivity))
    rcases le_total (c*x^k) d with h₁|h₂
    · rw [wall_stationary m hs] at hw
      exact (hb _ ⟨positive_cut_bound hk hc hM ⟨hx₀,(hx'.2.trans hq.2).le⟩ htx,h₁⟩).not_ge hw
    have hi := frac_falls m hp hc hv.le hx₀ hx'.2
      (fun _ h₃ => hn _ ⟨h₂.trans h₃.1,h₃.2.trans (cut.trans_le hvM)⟩)
    rw [he,frac,hs,div_self hx₀.ne'] at hi
    exact lt_irrefl _ hi
  rw [← hx]
  apply fall hqy (wall_cont m k c v).continuousOn
    (fun z _ => wall_deriv m k c v z)
  intro z hz
  have hz₀ := hq₀.trans hz.1
  have h₁ : c*z^k ≤ M :=
    (mul_le_of_le_one_right hc.le (pow_le_one₀ hz₀.le (hz.2.le.trans hy.2))).trans hM
  have hi := frac_falls m hp hc hv.le hq₀ hz.1
    (fun _ hh => hn _ ⟨hd.le.trans (cut.symm.trans_le hh.1),hh.2.trans h₁⟩)
  rw [he,frac,div_lt_one hz₀] at hi
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hi)

end
end OddSpin.Heat
