module

public import OddSpin.PowerRange

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace OddSpin.Mesh
open OneStep
noncomputable section

/-! The diagonal value at arbitrary finite depth, with the spin average
performed before the last power. The last two clauses are singled out
in the code only to make the restriction theorem definitionally simple. -/

variable (T : Trial) (p : ℕ) (a : ℝ)

def bondTerm (e : ℝ) :=
  back (T.earlier.map (Level.iid p))
    (fun w => Real.log (edgePower (group T.base p) (grouped T.tilt p) a T.m e w) / T.m)

def bond :=
  ∫ w, (bondTerm T p a 1 w + bondTerm T p a (-1) w)/2 ∂(group T.base p).outer

abbrev Cluster (T : Trial) (k : ℕ) := Fin k → T.Root
abbrev FieldState (T : Trial) (k n : ℕ) :=
  (Cluster T k × Cluster T k) × (Fin n → Cluster T k)

def arm (k n : ℕ) (e f : ℝ) (r : Fin n → Bool) :=
  back (T.earlier.map (fun L => (L.iid k).site n)) (fun w : FieldState T k n =>
    Real.log (starPower (group T.base k) (grouped T.tilt k) a T.m e f
      w.1.1 w.1.2 w.2 r) / T.m)

def cavityLog (k n : ℕ) (e f : ℝ) (w : FieldState T k n) :=
  ∑ r, fair n r * arm T a k n e f r w

def disorder (k n : ℕ) (w : FieldState T k n) :=
  avg4 (cavityLog T a k n 1 1 w) (cavityLog T a k n 1 (-1) w)
    (cavityLog T a k n (-1) 1 w) (cavityLog T a k n (-1) (-1) w)

def degree (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n+2 => ∫ w, disorder T a k n w ∂env (group T.base k) n

def poissonSite (k : ℕ) (r : ℝ≥0) :=
  ∫ n, degree T a k n ∂poissonMeasure r

def diagonal (b : ℝ) :=
  poissonSite T a (p-1) (rate p b a) - b^2/a^2 * ((p:ℝ)-1) * bond T p a

/-- All finite-level trials, including nonsymmetric ones. -/
def unrestricted (p : ℕ) (b a : ℝ) : ℝ := ⨅ T : Trial, diagonal T p a b

lemma bond_range (h : Small a T.m) : bond T p a ∈ interval 1 := by
  have hh {e : ℝ} (he : |e| ≤ 1) (w) : bondTerm T p a e w ∈ interval 1 :=
    back_mem _ (by fun_prop) (edge_log_range _ _ h he) w
  have hm (e) : Measurable (bondTerm T p a e) := back_meas _ (by fun_prop)
  unfold bond
  apply int_mem
  · fun_prop
  · intro w
    have h₁ := hh (e := 1) (by norm_num) w
    have h₂ := hh (e := -1) (by norm_num) w
    simp only [interval,Set.mem_Icc,Nat.cast_one] at h₁ h₂ ⊢
    constructor <;> linarith

lemma arm_meas (k n : ℕ) (e f : ℝ) (r : Fin n → Bool) :
    Measurable (arm T a k n e f r) := back_meas _ (by fun_prop)

lemma cavity_meas (k n : ℕ) (e f : ℝ) :
    Measurable (cavityLog T a k n e f) := by
  unfold cavityLog
  exact Finset.measurable_sum _ fun r _ => measurable_const.mul (arm_meas T a k n e f r)

lemma cavity_range (h : Small a T.m) (k n : ℕ) {e f : ℝ} (he : |e| ≤ 1)
    (hf : |f| ≤ 1) (w : FieldState T k n) :
    cavityLog T a k n e f w ∈ interval (n+1) :=
  convex_mem fair_nn (fair_sum n) fun r =>
    back_mem _ (by fun_prop) (fun w => star_log_range _ _ h he hf _ _ _ r) w

lemma disorder_range (h : Small a T.m) (k n : ℕ) (w : FieldState T k n) :
    disorder T a k n w ∈ interval (n+1) := by
  have hp : |(1:ℝ)| ≤ 1 := by norm_num
  have hn : |(-1:ℝ)| ≤ 1 := by norm_num
  exact avg4_mem (cavity_range T a h k n hp hp w) (cavity_range T a h k n hp hn w)
    (cavity_range T a h k n hn hp w) (cavity_range T a h k n hn hn w)

lemma degree_range (h : Small a T.m) (k n : ℕ) :
    |degree T a k n| ≤ (n:ℝ)*Real.log 2 := by
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  match n with
  | 0 => simp [degree]
  | 1 => simpa [degree] using hl
  | n+2 =>
    have hm : Measurable (disorder T a k n) :=
      meas_avg4 (cavity_meas _ _ _ _ _ _) (cavity_meas _ _ _ _ _ _)
      (cavity_meas _ _ _ _ _ _) (cavity_meas _ _ _ _ _ _)
    have hu := int_mem (env (group T.base k) n) hm (disorder_range T a h k n)
    rw [degree,abs_le]
    simp only [Set.mem_Icc,Nat.cast_add,Nat.cast_one] at hu
    push_cast
    constructor <;> linarith

lemma poisson_lower (h : Small a T.m) (k : ℕ) (r : ℝ≥0) :
    (∫ n : ℕ, -((n:ℝ)*Real.log 2) ∂poissonMeasure r) ≤ poissonSite T a k r := by
  have hi := (poisson_first r).mul_const (Real.log 2)
  have hj : Integrable (degree T a k) (poissonMeasure r) :=
    hi.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun n => (Real.norm_eq_abs _).trans_le (degree_range T a h k n))
  exact integral_mono hi.neg hj fun n => (abs_le.mp (degree_range T a h k n)).1

lemma lower_bound {p : ℕ} {a : ℝ} (hp : 1 ≤ p) (b : ℝ) (ha : 0 < a) (ha' : a ≤ 1/8) :
    BddBelow (Set.range (fun T => diagonal T p a b)) := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨(∫ n : ℕ, -((n:ℝ)*Real.log 2) ∂poissonMeasure (rate p b a)) -
    b^2/a^2 * ((p:ℝ)-1) * (1*Real.log 2),?_⟩
  rintro _ ⟨T,rfl⟩
  have h : Small a T.m := ⟨ha,ha',T.interior.1,T.interior.2⟩
  apply sub_le_sub (poisson_lower T a h _ _)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Nat.cast_one] using (bond_range T p a h).2

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
variable (X : Base Ω S) (t : Tilt Ω S) {m : ℝ} (hm : m ∈ Set.Ioo (0:ℝ) 1)

lemma bond_one :
    bond (one X t hm) p a = edge (group X p) (grouped t p) a m / m := by
  simp only [bond,bondTerm,one,edge,edgeLog,← integral_div]
  apply integral_congr_ae
  filter_upwards with w
  dsimp [List.map,back]
  ring!

lemma degree_one (k n : ℕ) :
    degree (one X t hm) a k n = atDegree (group X k) (grouped t k) a m n / m := by
  match n with
  | 0 | 1 => simp [degree,atDegree]
  | n+2 =>
    simp only [degree, atDegree, disorder, cavityLog,arm,one,← integral_div,
      localLog, quenched, logTerm]
    apply integral_congr_ae
    filter_upwards with w
    dsimp [List.map,back]
    simp only [← mul_div_assoc,← Finset.sum_div,avg4]
    ring!

theorem diagonal_one (b : ℝ) : diagonal (one X t hm) p a b = J X t p b a m := by
  rw [diagonal, bond_one, J,poissonSite,site]
  simp_rw [degree_one,integral_div]
  ring!

include hm in
theorem le_one_step {p : ℕ} {a : ℝ} (hp : 1 ≤ p) (b : ℝ) (ha : 0 < a) (ha' : a ≤ 1/8) :
    unrestricted p b a ≤ J X t p b a m :=
  (ciInf_le (lower_bound hp b ha ha') (one X t hm)).trans_eq (diagonal_one _ _ _ _ _ _)

end
end OddSpin.Mesh
