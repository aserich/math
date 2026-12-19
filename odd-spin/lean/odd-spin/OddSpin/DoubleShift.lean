module
public import OddSpin.FanPrice

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Separating the two distinguished neighbors

After the first two independent spins have been integrated we obtain the
same pair response as in the Jensen calculation. This checks both the
normalization and the placement of the logarithm.
-/
open Set OneStep Real Twist
variable {n : ℕ} {a m : ℝ} {G : ℝ × ℝ → ℝ}
  {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {X : Base Ω S} {z : Directing}

lemma shift_cont (a : ℝ) (q : Child) (hG : Continuous G) :
    Continuous (shiftPair a q G) := by
  unfold shiftPair
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ:=q.toMeasure)
      (f:=fun w r => extendPair G (a*r.val) w)
        (by unfold Function.uncurry extendPair;fun_prop) isCompact_univ)

lemma shifted (a : ℝ) (hG : Continuous G) (q : Child) (w : ℝ × ℝ) (v : ℝ) :
    extendPair (shiftPair a q G) v w =
      ∫ r, extendPair (extendPair G (a*r.val)) v w ∂q.toMeasure := by
  simp only [extendPair,shiftPair]
  conv_rhs => rw [integral_div]
  rw [integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop))]

lemma scale_rpow {x : ℝ} (hx : 0 < x) (y r : ℝ) :
    (x*y)^r = x^r * y^r := by
  rcases le_or_gt 0 y with h|h
  · exact Real.mul_rpow hx.le h
  rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg hx h),Real.rpow_def_of_neg h,
    Real.rpow_def_of_pos hx, Real.log_mul hx.ne' h.ne,add_mul,exp_add,mul_assoc]

lemma two_shift (hm : 0 ≤ m) (g : Realizes X z)
    (i j : Ω) (w : ℝ × ℝ) (hw : 0<w.1+w.2) :
    shiftPair a (g.root i) (shiftPair a (g.root j) (terminalPower m)) w =
      terminalPower m w * pairPower X 0 a m 1 1 i j ((w.1-w.2)/(w.1+w.2)) := by
  let f (r : Val × Val) :=
    extendPair (extendPair (terminalPower m) (a*r.2.val)) (a*r.1.val) w
  have hc : Continuous f := by
    unfold f extendPair
    have := terminal_cont hm
    fun_prop
  rw [shiftPair]
  simp_rw [shifted a (terminal_cont hm)]
  rw [← integral_prod f (cont_int hc),← ((g.law_leaf i).prod (g.law_leaf j)).map_eq,
    integral_map ((g.law_leaf i).prod (g.law_leaf j)).measurable.aemeasurable
      hc.aestronglyMeasurable,pairPower,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  let x := a*(g.leaf i r.1).val
  let y := a*(g.leaf j r.2).val
  have he (d e : ℝ) :
      terminalPower m (w.1*(1+d)*(1+e),w.2*(1-d)*(1-e)) =
      terminalPower m w * (1+perturb ((w.1-w.2)/(w.1+w.2)) d e)^m := by
    simp only [terminalPower,append_pair hw]
    rw [scale_rpow (by positivity)]
  have he' (d : ℝ) : extendPair (terminalPower m) y (w.1*(1+d),w.2*(1-d)) =
      terminalPower m w * mix 0 ((1+perturb ((w.1-w.2)/(w.1+w.2)) d y)^m)
        ((1+perturb ((w.1-w.2)/(w.1+w.2)) d (-y))^m) := by
    unfold extendPair
    rw [he d y]
    have hi := he d (-y)
    rw [←sub_eq_add_neg,sub_neg_eq_add] at hi
    rw [hi]
    unfold mix;ring
  simp only [pairIntegrand,Tilt.zero_bias,mul_zero,g.spin]
  change extendPair (extendPair (terminalPower m) y) x w = _ * two _ _ x y 0 0
  rw [extendPair,he' x,two]
  have hi := he' (-x)
  rw [←sub_eq_add_neg,sub_neg_eq_add] at hi
  rw [hi]
  unfold mix;ring

lemma bundle_pos (h : OneStep.Small a m) (s : Fin n → Val) (b : Fin n → Bool) :
    0 < (bundlePair a s b).1+(bundlePair a s b).2 := by
  have he (i : Fin n) : |sign (b i)*scaleVec a s i| ≤ a := by
    rw [abs_mul,abs_sign,one_mul]; exact h.scaled (abs_le.mpr (s i).prop)
  simp only [bundlePair,OneStep.up,down]
  apply add_pos <;> apply Finset.prod_pos <;> intro i _ <;> linarith [abs_le.mp (he i),h.small]

lemma reduced_charge (h : OneStep.Small a m) (g : Realizes X z) (i j : Ω)
    (w : Fin n → Ω) :
    charge a (terminalPower m) (push (g.root j) (push (g.root i) (g.root ∘ w))) =
      reduced X 0 a m 1 1 i j w := by
  have ht := terminal_cont h.interior.le
  let F := shiftPair a (g.root i) (shiftPair a (g.root j) (terminalPower m))
  have hc : Continuous F := shift_cont _ _ (shift_cont _ _ ht)
  have he := preserve_vec (fun i => g.law_leaf (w i))
  rw [charge_push a ht,charge_push a (shift_cont _ _ ht),charge,ProbabilityMeasure.toMeasure_pi]
  change (∫ s, toll a F s ∂Measure.pi (fun i => (g.root (w i)).toMeasure)) = _
  rw [←he.map_eq,integral_map he.measurable.aemeasurable (toll_cont a hc _).aestronglyMeasurable]
  unfold reduced integrate
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [orient_zero,toll,bg]
  apply Finset.sum_congr rfl
  intro b _
  unfold F
  rw [two_shift h.interior.le g i j _ (bundle_pos h _ _)]
  have hd : factors X a w s = scaleVec a (fun i => g.leaf (w i) (s i)) := by
    funext l; rw [factors,g.spin];rfl
  rw [hd];rfl


end
end OddSpin.Layer
