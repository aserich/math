module

public import OddSpin.StarIntegral

@[expose] public section
open MeasureTheory
namespace OddSpin.OneStep
open Twist
noncomputable section

/-! The n remaining fair coupling signs are averaged outside the logarithm.
Jensen removes them with the correct sign. The first two signs are
retained to obtain a uniform strict deficit. -/

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable (X : Base Ω S) (t : Tilt Ω S)
variable {n : ℕ} {a m e f : ℝ}

def logTerm (a m e f : ℝ) (i j : Ω) (w : Fin n → Ω) :=
  ∑ r, fair n r * Real.log (starPower X t a m e f i j w r)

def quenched (a m : ℝ) (i j : Ω) (w : Fin n → Ω) :=
  avg4 (logTerm X t a m 1 1 i j w) (logTerm X t a m 1 (-1) i j w)
    (logTerm X t a m (-1) 1 i j w) (logTerm X t a m (-1) (-1) i j w)

@[fun_prop] lemma quenched_meas {A : Type*} [MeasurableSpace A] (a m : ℝ)
    {i j : A → Ω} {w : A → Fin n → Ω} (hi : Measurable i) (hj : Measurable j)
    (hw : Measurable w) : Measurable (fun l => quenched X t a m (i l) (j l) (w l)) := by
  unfold quenched logTerm
  fun_prop

lemma logTerm_mem (h : Small a m) (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (i j : Ω) (w : Fin n → Ω) : logTerm X t a m e f i j w ∈
      Set.Icc (Real.log (lower (n+1))) (Real.log (upper (n+1))) :=
  convex_mem fair_nn (fair_sum n)
    fun r => log_mem (lower_pos _) (starPower_mem X t h he hf i j w r)

lemma quenched_mem (h : Small a m) (i j : Ω) (w : Fin n → Ω) :
    quenched X t a m i j w ∈ Set.Icc (Real.log (lower (n+1))) (Real.log (upper (n+1))) := by
  have hl := fun {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) =>
    logTerm_mem X t h he hf i j w
  have hp : |(1:ℝ)| ≤ 1 := by norm_num
  have hn : |(-1:ℝ)| ≤ 1 := by norm_num
  exact avg4_mem (hl hp hp) (hl hp hn) (hl hn hp) (hl hn hn)

lemma logTerm_le (h : Small a m) (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (i j : Ω) (w : Fin n → Ω) :
    logTerm X t a m e f i j w ≤ Real.log (reduced X t a m e f i j w) :=
  log_jensen fair_nn (fair_sum n)
    (fun r => (lower_pos _).trans_le (starPower_mem X t h he hf i j w r).1)
    ((lower_pos _).trans_le (reduced_mem X t h he hf i j w).1)
    (average_power X t h he hf i j w)

lemma logTerm_zero (a m e f : ℝ) (i j : Ω) (w : Fin n → Ω) :
    logTerm X 0 a m e f i j w = Real.log (reduced X 0 a m 1 1 i j w) := by
  have hh (r : Fin n → Bool) : starPower X 0 a m e f i j w r =
      reduced X 0 a m 1 1 i j w := by
    have hx : pairPower X 0 a m e f i j = pairPower X 0 a m 1 1 i j := by
      ext z; simp [pairPower, pairIntegrand]
    simp only [starPower,reduced,integrate,orient_zero,hx]
  unfold logTerm
  simp_rw [hh]
  rw [← Finset.sum_mul,fair_sum,one_mul]

lemma quenched_zero (a m : ℝ) (i j : Ω) (w : Fin n → Ω) :
    quenched X 0 a m i j w = Real.log (reduced X 0 a m 1 1 i j w) := by
  simp only [quenched, logTerm_zero, avg4]
  ring

lemma bg_pair_int (h : Small a m) (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (i j : Ω) (w : Fin n → Ω) :
    Integrable (fun s => bg m (factors X a w s) 0 (pairPower X t a m e f i j)) (seeds X n) := by
  simpa only [orient_zero] using bg_int X (0 : Tilt Ω S) h w (fun _ => false)
    (g := pairPower X t a m e f i j) (by fun_prop)
    (fun _ hz => pairPower_mem X t h hz he hf i j)

lemma bg_mass_int (h : Small a m) (w : Fin n → Ω) :
    Integrable (fun s => bg m (factors X a w s) 0 (fun _ => 1)) (seeds X n) := by
  simpa only [orient_zero] using bg_int X (0 : Tilt Ω S) h w (fun _ => false)
    (g := fun _ => 1) measurable_const (by intros; constructor <;> norm_num)

lemma reduced_avg (h : Small a m) (i j : Ω) (w : Fin n → Ω) :
    avg4 (reduced X t a m 1 1 i j w) (reduced X t a m 1 (-1) i j w)
      (reduced X t a m (-1) 1 i j w) (reduced X t a m (-1) (-1) i j w) =
    reduced X 0 a m 1 1 i j w := by
  have hi := fun {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) =>
    bg_pair_int X t h he hf i j w
  have hp : |(1:ℝ)| ≤ 1 := by norm_num
  have hn : |(-1:ℝ)| ≤ 1 := by norm_num
  simp only [reduced,integrate,orient_zero]
  rw [← integral_avg4 (hi hp hp) (hi hp hn) (hi hn hp) (hi hn hn)]
  apply integral_congr_ae
  filter_upwards with s
  rw [bg_avg]
  apply Finset.sum_congr rfl
  intro b _
  simp only [pairPower_avg X t h (bounds_values h (factors_bdd X h w s) b).2]

lemma reduced_high (h : Small a m) (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (i j : Ω) (w : Fin n → Ω) : reduced X t a m e f i j w ≤ 2 * mass X a m w := by
  simp only [reduced,mass,integrate, orient_zero]
  rw [← integral_const_mul]
  apply integral_mono (bg_pair_int X t h he hf i j w) ((bg_mass_int X h w).const_mul _)
  intro s
  apply bg_high h (factors_bdd X h w s)
  exact fun z hz => (pairPower_mem X t h hz he hf i j).2

lemma reduced_low (h : Small a m) {c : ℝ} {i j : Ω}
    (hc : ∀ z, |z| ≤ 1 → c ≤ coeffPair X t a m z i j) (w : Fin n → Ω) :
    c * mass X a m w ≤
    cross (reduced X t a m 1 1 i j w) (reduced X t a m 1 (-1) i j w)
      (reduced X t a m (-1) 1 i j w) (reduced X t a m (-1) (-1) i j w) := by
  have hi := fun {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) =>
    bg_pair_int X t h he hf i j w
  have hp : |(1:ℝ)| ≤ 1 := by norm_num
  have hn : |(-1:ℝ)| ≤ 1 := by norm_num
  simp only [reduced, mass, integrate,orient_zero]
  rw [← integral_cross (hi hp hp) (hi hp hn) (hi hn hp) (hi hn hn),
    ← integral_const_mul]
  apply integral_mono ((bg_mass_int X h w).const_mul c)
  · exact ((((hi hp hp).sub (hi hp hn)).sub (hi hn hp)).add (hi hn hn)).div_const _
  · intro s
    exact bg_cross_low h (factors_bdd X h w s) hc

end
end OddSpin.OneStep
