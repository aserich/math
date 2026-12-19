module

public import OddSpin.StepJet

@[expose] public section
open Real Filter Topology Set
namespace OddSpin.Heat.Leaf
noncomputable section

/-! # Preservation of the spatial bounds by every step of the recursion -/

variable (l : Leaf) {m : ℝ} (t x : ℝ)

lemma susc_lo (hm : 0 ≤ m) : 0 ≤ l.susc m t x := by
  let u := l.gain m t x
  have h := H_mono t x ((eg_const (2*m*u)).mul (l.eg1 m))
    ((l.eg2 m).add ((eg_const (m*u^2)).mul (l.egwt m))) fun z => by
      dsimp only [first,second]
      have h := add_nonneg (l.bp z) (mul_nonneg hm (sq_nonneg (l.u z-u)))
      linarith only [mul_nonneg (l.wt_pos m z).le h]
  rw [H_mul,H_add _ _ (l.eg2 m) ((eg_const (m*u^2)).mul (l.egwt m)),H_mul] at h
  change 2*m*u*l.k1 m t x ≤ l.k2 m t x + m*u^2*l.k0 m t x at h
  have hk : l.k1 m t x = u*l.k0 m t x :=
    (div_mul_cancel₀ _ (l.k0_pos _ _ _).ne').symm
  rw [hk] at h
  exact sub_nonneg.mpr ((le_div_iff₀ (l.k0_pos m t x)).mpr (by
    change m*u^2 * l.k0 m t x ≤ _
    linarith))

lemma susc_hi (hm : m ≤ 1) : l.susc m t x ≤ 1-l.gain m t x^2 := by
  let u := l.gain m t x
  have h := H_mono t x ((l.eg2 m).add ((eg_const (2*(1-m)*u)).mul (l.eg1 m)))
    ((eg_const (1+(1-m)*u^2)).mul (l.egwt m)) fun z => by
      dsimp only [first,second]
      have h := add_nonneg (sub_nonneg.mpr (l.bv z))
        (mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (l.u z-u)))
      linarith only [mul_nonneg (l.wt_pos m z).le h]
  rw [H_add _ _ (l.eg2 m) ((eg_const (2*(1-m)*u)).mul (l.eg1 m)),H_mul,H_mul] at h
  change l.k2 m t x + 2*(1-m)*u*l.k1 m t x ≤ (1+(1-m)*u^2)*l.k0 m t x at h
  have hk : l.k1 m t x = u*l.k0 m t x :=
    (div_mul_cancel₀ _ (l.k0_pos _ _ _).ne').symm
  rw [hk] at h
  exact sub_le_iff_le_add.mpr ((div_le_iff₀ (l.k0_pos m t x)).mpr (by
    change _ ≤ (1-u^2 + m*u^2) * l.k0 m t x
    linarith))

lemma gain_bound (hm : m ∈ Icc (0:ℝ) 1) : |l.gain m t x| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  linarith [l.susc_lo t x hm.1,l.susc_hi t x hm.2]

lemma susc_bound (hm : m ∈ Icc (0:ℝ) 1) : |l.susc m t x| ≤ 1 := by
  rw [abs_of_nonneg (l.susc_lo _ _ hm.1)]
  linarith [l.susc_hi t x hm.2,sq_nonneg (l.gain m t x)]

lemma ratio_bound (hm : m ∈ Icc (0:ℝ) 1) : |l.ratio m t x| ≤ 1 := by
  have he : l.ratio m t x = l.susc m t x + m*l.gain m t x^2 := by simp [susc]
  have := hm.1
  rw [he,abs_of_nonneg (add_nonneg (l.susc_lo t x hm.1) (by positivity))]
  linarith [l.susc_hi t x hm.2,mul_nonneg (sub_nonneg.mpr hm.2) (sq_nonneg (l.gain m t x))]

lemma abs_factor {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul ha hb (abs_nonneg _) zero_le_one

lemma abs_scale {a b c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ 1) : |a*b| ≤ c := by
  rw [abs_mul]
  simpa using mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma third_bound (hm : m ∈ Icc (0:ℝ) 1) {C : ℝ} (hC : ∀ z, |l.w z| ≤ C) :
    |l.k3 m t x/l.k0 m t x| ≤ C+4 := by
  have ha : |m| ≤ 1 := by rw [abs_of_nonneg hm.1]; exact hm.2
  have hb (z : ℝ) : |l.third m z| ≤ (C+4)*l.wt m z := by
    rw [third,abs_mul,abs_of_pos (l.wt_pos _ _),mul_comm (C+4)]
    apply mul_le_mul_of_nonneg_left _ (l.wt_pos _ _).le
    have h1 := abs_scale (abs_scale (abs_scale (le_of_eq (abs_of_pos (by norm_num : (0:ℝ) < 3)))
      ha) (l.bu z)) (l.av z)
    have h2 : |m^2 * l.u z^3| ≤ 1 := abs_factor (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha)
      (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (l.bu z))
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith [hC z]))
  rw [abs_div,abs_of_pos (l.k0_pos _ _ _),div_le_iff₀ (l.k0_pos _ _ _),k3,k0,← H_mul,abs_le]
  constructor
  · have h := H_mono t x ((eg_const (-(C+4))).mul (l.egwt m)) (l.eg3 m)
      fun z => by rw [neg_mul]; exact (abs_le.mp (hb z)).1
    rw [H_mul,neg_mul] at h
    rwa [H_mul]
  exact H_mono t x (l.eg3 m) ((eg_const (C+4)).mul (l.egwt m)) fun z => (abs_le.mp (hb z)).2

lemma cubic_bound (hm : m ∈ Icc (0:ℝ) 1) {C : ℝ} (hC : ∀ z, |l.w z| ≤ C) :
    |l.cubic m t x| ≤ C+7 := by
  have ha : |m| ≤ 1 := by rw [abs_of_nonneg hm.1]; exact hm.2
  have h1 := abs_factor (abs_factor ha (l.ratio_bound t x hm)) (l.gain_bound t x hm)
  have h2 := abs_scale (abs_scale (abs_scale (le_of_eq (abs_of_pos (by norm_num : (0:ℝ) < 2)))
      ha) (l.gain_bound t x hm)) (l.susc_bound t x hm)
  unfold cubic
  exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans (by
    linarith [l.third_bound t x hm hC]))

end
end OddSpin.Heat.Leaf
