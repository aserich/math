module
public import UE.Moment

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}
variable {d : Market k} {Y : Sample V M m k}

omit [DecidableEq V] [DecidableEq A] [Nonempty A] in
theorem bias_nn (W : Rules A M k) (m) (z : V → A) : 0 ≤ bias W m z :=
  pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (W.phi_mem _).1) _

omit [DecidableEq V] [DecidableEq A] in
theorem bias_band (W : Rules A M k) (z : V → A) (m : ℕ)
    (h : Fintype.card A * m * skew z ^ k ≤ t) :
    bias W m z ∈ Set.Icc (1-t) (exp t) := by
  let y := Fintype.card A * W.phi (empirical z)
  have hy : 0 ≤ y := mul_nonneg (by positivity) (W.phi_mem _).1
  have he : |y-1| ≤ Fintype.card A * skew z ^ k := by
    have hh := mul_le_mul_of_nonneg_left (W.phi_error (empirical z))
      (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
    have he' : y-1 = Fintype.card A * (W.phi (empirical z) - (Fintype.card A:ℝ)⁻¹) := by
      rw [mul_sub,mul_inv_cancel₀ (by positivity)]
    rw [he',abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hh
  have hh : |m * (y-1)| ≤ t := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    linarith only [h]
  constructor
  · have hb := one_add_mul_le_pow (show -2 ≤ y-1 by linarith only [hy]) m
    rw [show 1+(y-1) = y from by ring] at hb
    exact le_trans (by linarith only [(abs_le.mp hh).1]) hb
  · have hb : y ≤ exp (y-1) := by simpa using add_one_le_exp (y-1)
    exact (pow_le_pow_left₀ hy hb m).trans
      (by rw [← exp_nat_mul];exact exp_le_exp.mpr (abs_le.mp hh).2)

omit [DecidableEq V] [DecidableEq A] in
theorem cubic_scale (hk : 3 ≤ k) (hm : m ≤ Fintype.card V)
    (hz : skew z ≤ t) (ht : t ≤ 1) :
    Fintype.card A*m*skew z ^ k ≤ Fintype.card A*Fintype.card V*t^3 := by
  have hn := skew_nn z
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by positivity))
    ((pow_le_pow_of_le_one hn (hz.trans ht) hk).trans (pow_le_pow_left₀ hn hz _))
    (pow_nonneg hn _) (by positivity)

omit [DecidableEq A] in
theorem near_bias (W : Rules A M k) (hk : 3 ≤ k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [Nonempty V],
      Fintype.card V = n → ∀ {m}, m ≤ n → ∀ z : V → A, skew z ≤ radius n →
      bias W m z ∈ Set.Icc (1-ε) (1+ε) := by
  filter_upwards [radius_scale (Fintype.card A) he,radius_lim.eventually (ge_mem_nhds zero_lt_one)]
    with n hh hr
  intro V _ _ hn m hm z hz
  subst n
  have hb := bias_band W z m (cubic_scale hk hm hz hr)
  exact ⟨le_trans (sub_le_sub le_rfl hh.1) hb.1,hb.2.trans hh.2⟩

omit [DecidableEq V] [DecidableEq A] in
theorem moderate_bias (W : Rules A M k) (hk : 3 ≤ k) (hm : m ≤ Fintype.card V)
    (hz : skew z ≤ t) (ht : t ≤ 1) (hq : Fintype.card A*t ≤ 1/8) :
    bias W m z ≤ exp (skew z ^ 2/8*Fintype.card V) := by
  refine (bias_band W z m ?_).2
  have hs := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
  exact (cubic_scale hk hm le_rfl (hz.trans ht)).trans
    (by linarith only [mul_le_mul_of_nonneg_right (hs.trans hq) (show 0 ≤ skew z^2 * Fintype.card V by positivity)])

end
end UE

