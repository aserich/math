module
public import OddSpin.BorelLog

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Agreement of the bond term, without a mesh restriction -/
open Kernel Moment
variable {m a : ℝ} {ms : List ℝ} {k : ℕ}

lemma bill_atoms {A B : Type} [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B]
    [TopologicalSpace.MetrizableSpace B] [CompactSpace B]
    (f : A → B) (P : Law A) (m : ℝ) (g : B → ℝ) :
    bill (atoms f P).toMeasure m g = free P m (g ∘ f) := by
  simp only [bill,free,Layer.norm,atoms_avg]
  rfl

def bondLog (a : ℝ) (x : ℝ) := Real.log (1+a*x)

lemma bondLog_cont (ha : |a| < 1) : Continuous (fun x : Val => bondLog a x.val) := by
  unfold bondLog
  apply Continuous.log (by fun_prop)
  intro x
  have hh : |a*x.val| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr x.prop)).trans_lt ha
  exact ne_of_gt (by linarith [(abs_lt.mp hh).1])

lemma quote1_score (ha : |a| < 1) (x : Layer.Trial ms) :
    quote1 (bondLog a) ms (injectMark x) = score x (increment sign a) := by
  induction ms with
  | nil => rw [quote1,polar_atomic,single_thermal ha];rfl
  | cons m ms ih =>
    rw [quote1,score]
    change Layer.Spin (m::(ms++[1])) at x
    change bill (atoms (injectMark (ms:=ms++[1])) (Layer.kids x)).toMeasure m _ = _
    rw [bill_atoms]
    exact congrArg (free _ m) (funext ih)

def signedBond (a : ℝ) (x : Nested (mesh ms)) :=
  (quote1 (bondLog a) (0::ms) x + quote1 (bondLog (-a)) (0::ms) x)/2

lemma signedBond_atomic (ha : Tiny a) (x : Layer.Mark ms) :
    signedBond a (injectMark x) = signedLog x sign a := by
  unfold signedBond
  rw [quote1_score ha.abs,quote1_score (a:=-a) (by rw [abs_neg]; exact ha.abs),
    signedLog,show increment (fun x => -sign x) a = increment sign (-a) by funext x;simp [increment]]

theorem signedBond_dot (ha : Tiny a) (ho : ordered ms) (x : Nested (mesh ms)) :
    signedBond a x = -(a^2/2) * dot a (borelBox x) oneVec := by
  obtain ⟨z,hz⟩ := atomic_seq x
  have h : Continuous (signedBond a (ms:=ms)) :=
    ((quote1_cont (bondLog_cont ha.abs) (0::ms)).add
      (quote1_cont (bondLog_cont (a:=-a) (by rw [abs_neg]; exact ha.abs)) _)).div_const _
  refine tendsto_nhds_unique ((h.tendsto x).comp hz) ?_
  have hq := dot_limit ha (fun i => vec_cube (z i)) (fun _ => oneVec_cube) (borel_cube x)
    oneVec_cube (borel_app hz) (constant_approaches oneVec)
  refine (hq.const_mul _).congr' (Eventually.of_forall fun i => ?_)
  exact ((signedBond_atomic ha (z i)).trans
    (single_log _ (levels_of_ordered ho) ha)).symm

lemma bond_read (X : Literal.Trial) {x : Nested (mesh X.levels)}
    (h : Represents (0::X.levels) X.spin x) (p : ℕ) {e : ℝ} (he : |e*a| < 1) :
    bond X p a e = quote1 (bondLog (e*a)) (0::X.levels) (multiply p x) := by
  rw [←one_log (multiply_law X h p) (bondLog_cont he),log_cascade (X.ladder.ordered le_rfl)]
  rfl

theorem bond_value (X : Literal.Trial) {x : Nested (mesh X.levels)}
    (h : Represents (0::X.levels) X.spin x) (ha : Tiny a) (p : ℕ) :
    (bond X p a 1 + bond X p a (-1))/2 = -(a^2/2) * dot a (borelBox x^p) oneVec := by
  rw [bond_read X h p (e:=1) (by rw [one_mul]; exact ha.abs),
    bond_read X h p (e:=-1) (by rw [neg_one_mul,abs_neg]; exact ha.abs),
    one_mul,neg_one_mul,←(times_box p x).dot_eq]
  exact signedBond_dot ha (X.ladder.ordered le_rfl) _


end
end OddSpin.Literal
