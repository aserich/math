module

public import OddSpin.Twist

@[expose] public section

/-!
Quantitative Jensen gap and strict separation for four sign choices.
Averaging a star over all except two groups of new signs gives the
four entries A,B,C,D. The first and fourth have the same parity.
-/

namespace OddSpin.Twist

noncomputable section

def cross (A B C D : ℝ) : ℝ := (A-B-C+D)/4

def fourGap (A B C D : ℝ) : ℝ :=
  Real.log ((A+B+C+D)/4) -
    (Real.log A+Real.log B+Real.log C+Real.log D)/4

theorem pairGap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((x-y)/2)^2 / ((x+y)/2)^2 / 2 ≤
      Real.log ((x+y)/2) - (Real.log x + Real.log y)/2 := by
  have hp : 0 < 1-((x-y)/2)^2/((x+y)/2)^2 := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hx hy]
  rw [log_pair_identity hx hy]
  linarith [Real.log_le_sub_one_of_pos hp]

theorem pairGap_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ Real.log ((x+y)/2) - (Real.log x + Real.log y)/2 :=
  le_trans (by positivity) (pairGap hx hy)

theorem fourGap_lower {A B C D : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (hu : A+B+C+D ≤ 16) :
    (cross A B C D)^2/32 ≤ fourGap A B C D := by
  let x := (A+D)/2
  let y := (B+C)/2
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hxy : (x+y)/2 = (A+B+C+D)/4 := by unfold x y; ring
  have hcd : (x-y)/2 = cross A B C D := by unfold x y cross; ring
  have hsum : (x+y)/2 ≤ 4 := by linarith
  have hcross : cross A B C D ^2 / 32 ≤ ((x-y)/2)^2 / ((x+y)/2)^2 / 2 := by
    rw [hcd]
    have hsq : ((x+y)/2)^2 ≤ 4^2 := by gcongr
    have := div_le_div_of_nonneg_left (sq_nonneg (cross A B C D))
       (by positivity : 0 < ((x+y)/2)^2) hsq
    linarith
  have hm := hcross.trans (pairGap hx hy)
  rw [hxy] at hm
  have h1 := pairGap_nonneg ha hd
  have h2 := pairGap_nonneg hb hc
  change 0 ≤ Real.log x - _ at h1
  change 0 ≤ Real.log y - _ at h2
  unfold fourGap
  linarith

/-- The higher odd coefficients have a strictly smaller scale. -/
theorem first_dominates {p : ℕ} (_hp : 0 < p) {a k K main tail : ℝ} (ha : 0 < a)
    (hsmall : 2*K * a ^ ((2:ℝ)/p) ≤ k)
    (hl : k * a ^ ((6:ℝ)-4/p) ≤ |main|)
    (ht : |tail| ≤ K * a ^ ((6:ℝ)-2/p)) :
    (k/2) * a ^ ((6:ℝ)-4/p) ≤ |main+tail| := by
  have he : a ^ ((6:ℝ)-2/p) = a ^ ((2:ℝ)/p) * a ^ ((6:ℝ)-4/p) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  rw [he] at ht
  have hs := mul_le_mul_of_nonneg_right hsmall
    (Real.rpow_nonneg ha.le ((6:ℝ)-4/p))
  have he' : |main| ≤ |main+tail|+|tail| := by
    simpa only [add_sub_cancel_right] using (abs_sub (main+tail) tail)
  linarith

/-- Scale of the Jensen deficit at the site. -/
theorem site_lower {p : ℕ} (_hp : 0 < p) {a k A B C D : ℝ} (ha : 0 < a)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hu : A+B+C+D ≤ 16) (hk : 0 ≤ k)
    (hL : (k/2) * a ^ ((6:ℝ)-4/p) ≤ |cross A B C D|) :
    k^2 / 128 * a ^ ((12:ℝ)-8/p) ≤ fourGap A B C D := by
  have hpow : a ^ ((12:ℝ)-8/p) = (a ^ ((6:ℝ)-4/p))^2 := by
    rw [← Real.rpow_mul_natCast ha.le]
    push_cast
    congr 1
    ring
  rw [hpow]
  have hsq := pow_le_pow_left₀ (by positivity) hL 2
  rw [sq_abs] at hsq
  apply le_trans _ (fourGap_lower hA hB hC hD hu)
  linarith

/-- Rate comparison in the original parameter a, with arbitrary positive constants. -/
theorem powers_separate {p : ℕ} {a s E : ℝ} (ha : 0 < a)
    (hc : E * a ^ ((8:ℝ)/p) < s) :
    E*a^12 < s*a^((12:ℝ)-8/p) := by
  have hpow : a^12 = a^((8:ℝ)/p) * a^((12:ℝ)-8/p) := by
    rw [← Real.rpow_add ha, add_sub_cancel, ← Real.rpow_natCast]
    norm_num
  rw [hpow, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos ha _)

/-- The edge intensity grows as λ = b²/a², so an order-a¹⁴
    logarithmic loss contributes only order a¹² to the objective. -/
theorem scaled_edge {p : ℕ} (hp : 1 ≤ p) {a m I D b : ℝ}
    (hm : 1/2 ≤ m) (hI : 1/2 ≤ I)
    (ha : 0 < a) (ha' : a ≤ 1/8) (hD : |D| ≤ 2*a^7) :
    (b^2 / a^2)*((p:ℝ)-1)*edgeGap m I D ≤ (32*b^2*((p:ℝ)-1))*a^12 := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h := (edge_bound hm hI ha ha' hD).2
  calc
    _ ≤ (b^2/a^2)*((p:ℝ)-1)*(32*a^14) := by gcongr
    _ = _ := by field_simp

/-- The algebraic final comparison. It allows averaging on a good event
    of probability δ. The two displayed inequalities are hypotheses on
    the changes of the site and normalized edge log values. -/
theorem separate {p : ℕ} (hp : 1 ≤ p) {a b k δ S S' H H' : ℝ}
    (ha : 0 < a)
    (he : H'-H ≤ 32*a^14)
    (hs : δ*(k^2/128)*a^((12:ℝ)-8/p) ≤ S-S')
    (hsmall : 32*b^2*((p:ℝ)-1)*a^((8:ℝ)/p) < δ*(k^2/128)) :
    S' + (b^2/a^2)*((p:ℝ)-1)*H' < S + (b^2/a^2)*((p:ℝ)-1)*H := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hcost : (b^2/a^2)*((p:ℝ)-1)*(H'-H) ≤ 32*b^2*((p:ℝ)-1)*a^12 := by
    calc
      _ ≤ (b^2/a^2)*((p:ℝ)-1)*(32*a^14) := by gcongr
      _ = _ := by field_simp
  linarith [powers_separate ha hsmall]

end
end OddSpin.Twist

