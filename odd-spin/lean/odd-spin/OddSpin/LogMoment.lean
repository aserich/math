module
public import OddSpin.Filled

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Logarithmic score as a series of prescribed-tree moments -/

open Set
variable {X : Type} {ms : List ℝ} {D : X → ℝ} {t : ℝ}

lemma fill_one (F : Observable) :
    filled F 1 = F 1 (Finset.range 1) (add 0 0 0 0) := by
  simp [filled,law,integral_dirac]

lemma first_good : Good 1 (add 0 0 0 0) := by
  have h := good_ae 1
  simpa [law] using h

lemma logD_bound (x : Tower X ms) (hm : Levels 0 ms) (hd : ∀ a, |D a| ≤ 1)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (j : ℕ) :
    |mean (changed x (increment D t)) (weight D t) -
      ∑ i ∈ Finset.range j, t^i * ((-1:ℝ)^i * power x D (i+1))| ≤
        cap j 1 1 * t^j := by
  have hh := evolves (k:=1) x hm hd (F:=fun _ _ => 1) (by simp) zero_lt_one
    (by intros; rfl)
  have ha := remainder hh j ht le_rfl (range_small 1) first_good
  have hb (i : ℕ) := (fill_one _).symm.trans (filled_first x D i)
  have hc := (fill_one _).symm.trans ((filled_obs (changed x (increment D t))
    (weight D t) 1).trans (filled_unit _ _ hm.ok))
  rw [move_zero] at ha
  unfold partialSum at ha
  simp only [move,hc,hb,Finset.card_range] at ha
  exact ha

def logTerm (x : Tower X ms) (D : X → ℝ) (t : ℝ) (i : ℕ) :=
  (t^(i+1) / (i+1:ℝ)) * ((-1:ℝ)^i * power x D (i+1))

lemma logTerm_bd (x : Tower X ms) (hd : ∀ a, |D a| ≤ 1)
    (ht : 0 ≤ t) (i : ℕ) :
    |logTerm x D t i| ≤ t^(i+1) := by
  have hb := power_bd x hd (i+1)
  rw [logTerm,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by
    positivity : 0 ≤ t^(i+1)/(i+1:ℝ))]
  exact (mul_le_of_le_one_right (by positivity) hb).trans
    (div_le_self (by positivity) (by simp))

theorem logTail (x : Tower X ms) (hm : Levels 0 ms) (hd : ∀ a, |D a| ≤ 1)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (j : ℕ) :
    |score x (increment D t) - ∑ i ∈ Finset.range j, logTerm x D t i| ≤
      cap j 1 1 * t^(j+1) := by
  apply powerBound (f:=fun s => score x (increment D s) - ∑ i ∈ Finset.range j, logTerm x D s i)
    (g:=fun s => mean (changed x (increment D s)) (weight D s) -
      ∑ i ∈ Finset.range j, s^i * ((-1:ℝ)^i * power x D (i+1))) ht.1
  · have h0 : increment D 0 = (fun _ => 0) := by ext; simp [increment]
    simp [h0,empty_score,logTerm]
  · intro s hs
    apply (scoreD x (V:=increment D) (incD hd ⟨hs.1,hs.2.trans ht.2⟩)).sub
    apply HasDerivAt.fun_sum
    intro i _
    convert (((hasDerivAt_pow (i+1) s).div_const (i+1:ℝ)).mul_const
      ((-1:ℝ)^i * power x D (i+1))) using 1
    all_goals first | rfl | simp; field_simp; simp
  intro s hs
  exact (logD_bound x hm hd ⟨hs.1,hs.2.trans ht.2⟩ j).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (cap_pos ..) (by simp)) (pow_nonneg hs.1 _))

theorem logSeries (x : Tower X ms) (hm : Levels 0 ms) (hd : ∀ a, |D a| ≤ 1)
    (ht : t ∈ Ico (0:ℝ) (1/8)) :
    HasSum (logTerm x D t) (score x (increment D t)) := by
  have hu : 8*t < 1 := by linarith [ht.2]
  have hb := ht.1
  have hs : Summable (logTerm x D t) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hb (by linarith [ht.2])).mul_right t) fun i => ?_
    rw [Real.norm_eq_abs,← pow_succ]
    exact logTerm_bd x hd ht.1 i
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 8*t) hu).const_mul
    ((2:ℝ)^((1:ℕ)+1)*t)
  rw [mul_zero] at hl
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs.norm).2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hl
  rw [Real.norm_eq_abs,abs_sub_comm]
  refine (logTail x hm hd (show t ∈ Icc (0:ℝ) (1/2) from
    ⟨hb,by linarith [ht.2]⟩) i).trans ((mul_le_mul_of_nonneg_right
      (cap_small i 1 1) (pow_nonneg hb _)).trans (le_of_eq ?_))
  simp only [mul_pow,pow_succ]; ring


end
end OddSpin.Layer
