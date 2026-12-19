module

public import OddSpin.Maximum

@[expose] public section
open Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-! # Comparison on the whole space -/

lemma barrier_le {a b t x y ε C W : ℝ}
    (hε : 0 < ε) (ht : t ∈ Icc a b)
    (hd : -(C+2*|x|+2*|y|) ≤ W)
    (hn : W + barrier b ε t x y < 0) :
    |x| + |y| ≤ C + 10/ε := by
  have he : 1 ≤ exp (5*(b-t)) := one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2))
  have h0 : W + ε*(1+x^2+y^2) < 0 := lt_of_le_of_lt
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show ε ≤ ε*exp (5*(b-t)) by simpa using mul_le_mul_of_nonneg_left he hε.le)
      (by positivity))) hn
  have hx : 3*|x| ≤ ε*x^2+5/ε := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hε]
    nlinarith [sq_nonneg (ε*|x|-2),sq_abs x,mul_nonneg hε.le (abs_nonneg x),
      congrArg (ε^2 * ·) (sq_abs x)]
  have hy : 3*|y| ≤ ε*y^2+5/ε := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hε]
    nlinarith [sq_nonneg (ε*|y|-2),sq_abs y,mul_nonneg hε.le (abs_nonneg y),
      congrArg (ε^2 * ·) (sq_abs y)]
  rw [show (10:ℝ)/ε = 5/ε+5/ε by ring]
  linarith

def Cts (W : Field) := Continuous fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2
def GrowthBound (a b : ℝ) (W : Field) :=
  ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x y, -(C+2*|x|+2*|y|) ≤ W t x y

lemma bound_of_lip {W : Field} {a b : ℝ} (hab : a ≤ b)
    (hw : Cts W) (h : ∀ t ∈ Icc a b, ∀ x y,
      W t 0 0 - W t x y ≤ 2*|x|+2*|y|) : GrowthBound a b W := by
  have h0 : Continuous (fun t => W t 0 0) := by
    unfold Cts at hw
    exact hw.comp (show Continuous (fun t : ℝ => (t,(0:ℝ),(0:ℝ))) by fun_prop)
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) h0.continuousOn
  refine ⟨-W t 0 0,fun r hr x y => ?_⟩
  have hle : W t 0 0 ≤ W r 0 0 := ht hr
  linarith [h r hr x y]

theorem comparison {W : Field} {a b : ℝ} (hw : Cts W) (hg : GrowthBound a b W)
    (hd : ∀ t ∈ Ico a b, ∀ x y, W t x y < 0 → supersolution W t x y)
    (hf : ∀ x y, 0 ≤ W b x y) (t : ℝ) (ht : t ∈ Icc a b) (x y : ℝ) :
    0 ≤ W t x y := by
  obtain ⟨C,hC⟩ := hg
  have aux (ε : ℝ) (hε : 0 < ε) : 0 ≤ W t x y + barrier b ε t x y := by
    by_contra! hn
    let R := C + 10/ε
    let S := Icc a b ×ˢ Icc (-R) R ×ˢ Icc (-R) R
    let V := fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2 + barrier b ε p.1 p.2.1 p.2.2
    have hmem (s : ℝ) (hs : s ∈ Icc a b) (z w : ℝ) (h : V (s,z,w) < 0) :
        (s,z,w) ∈ S := by
      have hzw : |z|+|w| ≤ R := barrier_le hε hs (hC s hs z w) h
      exact ⟨hs,abs_le.mp (by linarith [abs_nonneg w]),abs_le.mp (by linarith [abs_nonneg z])⟩
    have hc : Continuous V := by
      unfold V; exact hw.add (by unfold barrier; fun_prop)
    obtain ⟨⟨r,z,w⟩,hr,hmin⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMinOn
      ⟨_,hmem _ ht x y hn⟩ hc.continuousOn
    have hv : V (r,z,w) < 0 := lt_of_le_of_lt (hmin (hmem _ ht x y hn)) hn
    change W r z w + barrier b ε r z w < 0 at hv
    have hneg : W r z w < 0 := by unfold barrier at hv; linarith [show 0 ≤ ε*exp (5*(b-r))*(1+z^2+w^2) by positivity]
    have hrt : r ∈ Icc a b := hr.1
    have hr' : r < b := hrt.2.lt_of_ne (by
      rintro rfl; exact hneg.not_ge (hf _ _))
    exact no_min hr' hε (hd r ⟨hrt.1,hr'⟩ z w hneg) fun s hs v u => by
      by_cases hu : V (s,v,u) < 0
      · exact hmin (hmem _ ⟨hrt.1.trans hs.1, hs.2⟩ v u hu)
      exact hv.le.trans (not_lt.mp hu)
  have he : Continuous (fun ε => W t x y + barrier b ε t x y) := by
    unfold barrier; fun_prop
  simpa [barrier] using
    (ge_of_tendsto (he.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
      (eventually_mem_nhdsWithin.mono aux))

end
end OddSpin.Heat
