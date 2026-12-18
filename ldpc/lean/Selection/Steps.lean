module
public import Selection.Rate

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

theorem Regular.steps_add (r : Regular L) (d : ℕ) (hf : Continuous f)
    (hg : Continuous g) (u : S → ℝ) :
    steps L d (fun x => f x + g x) u = steps L d f u + steps L d g u :=
  (r.batch_reg d).add (hf.comp (continuous_const.mul (word_ct d)))
    (hg.comp (continuous_const.mul (word_ct d)))

theorem Regular.steps_left (r : Regular L) (d : ℕ) (hf : Continuous f)
    (a : ℝ) (u : S → ℝ) :
    steps L d (fun x => a * f x) u = a * steps L d f u :=
  (r.batch_reg d).left a (hf.comp (continuous_const.mul (word_ct d)))

theorem Regular.steps_div (r : Regular L) (d : ℕ) (hf : Continuous f)
    (a : ℝ) (u : S → ℝ) :
    steps L d (fun x => f x / a) u = steps L d f u / a :=
  (r.batch_reg d).div a (hf.comp (continuous_const.mul (word_ct d)))

theorem Regular.steps_probe (r : Regular L) (d : ℕ) (u : S → ℝ) (i : S) :
    steps L d (fun v => v i) u = u i * L (fun w => w i) ^ d := by
  change batch L d (fun w => u i * ∏ j, w j i) = _
  rw [(r.batch_reg d).left (f := fun w => ∏ j, w j i) _ (by
    exact (continuous_apply _).comp (word_ct _)),batch_pow r (continuous_apply i)]

theorem Regular.steps_scale (r : Regular L) (d : ℕ) (hf : Continuous f)
    (a : ℝ) (u : S → ℝ) :
    steps (a • L) d f u = a ^ d * steps L d f u := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    simp only [steps_succ, Pi.smul_apply, smul_eq_mul, ih]
    rw [r.left (f := fun v => steps L d f (u*v)) (a^d) ((r.steps_ct d hf).comp (continuous_const.mul continuous_id)),
      pow_succ',mul_assoc]

/-- One event, as an operator on continuous tests. -/
def eventOp (r : Regular L) : Module.End ℝ C(S → ℝ, ℝ) where
  toFun h := ⟨steps L 1 h,r.steps_ct 1 h.continuous⟩
  map_add' h k := ContinuousMap.ext (r.steps_add 1 h.continuous k.continuous)
  map_smul' c h := ContinuousMap.ext (r.steps_left 1 h.continuous c)

theorem eventOp_apply (r : Regular L) (h : C(S → ℝ,ℝ)) (u : S → ℝ) :
    eventOp r h u = L fun v => h (u*v) := steps_one _ _ _

theorem eventOp_add (r : Regular L) (s : Regular K) :
    eventOp (r.add_reg s) = eventOp r + eventOp s := by
  ext h u
  simp only [LinearMap.add_apply,ContinuousMap.add_apply,eventOp_apply,Pi.add_apply]

theorem eventOp_pow (r : Regular L) (h : C(S → ℝ,ℝ)) (n : ℕ) :
    ⇑((eventOp r ^ n) h) = steps L n h := by
  induction n with
  | zero => ext u; simp
  | succ n ih =>
    ext u
    rw [pow_succ', mul_apply_eq_comp,eventOp_apply,ih,steps_succ]

theorem eventOp_commute (r : Regular L) (s : Regular K) :
    Commute (eventOp r) (eventOp s) := by
  change eventOp r * eventOp s = eventOp s * eventOp r
  ext h u
  simp only [mul_apply_eq_comp,eventOp_apply]
  rw [r.flip s (f := fun v w => h (u * v * w))
    (h.continuous.comp ((continuous_const.mul continuous_fst).mul continuous_snd))]
  exact congrArg K (funext fun w =>
    congrArg L (funext fun v => congrArg h (mul_right_comm _ _ _)))

open Finset.HasAntidiagonal

theorem steps_binomial (r : Regular L) (s : Regular K) (hf : Continuous f)
    (u : S → ℝ) (n : ℕ) :
    steps (L+K) n f u = ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) *
      steps L ij.1 (steps K ij.2 f) u := by
  let h : C(S → ℝ,ℝ) := ⟨f,hf⟩
  change steps (L+K) n h u = _
  rw [← eventOp_pow (r.add_reg s) h, eventOp_add r s, (eventOp_commute r s).add_pow',
    LinearMap.sum_apply, ContinuousMap.sum_apply]
  apply sum_congr rfl
  intro ij _
  rw [LinearMap.smul_apply,mul_apply_eq_comp,ContinuousMap.smul_apply,nsmul_eq_mul,
    eventOp_pow,eventOp_pow]
  rfl

theorem fact_choose {i j n : ℕ} (h : i+j = n) (x : ℝ) :
    (n.choose i : ℝ) * x / n.factorial = x / j.factorial / i.factorial := by
  have hh : (n.choose i : ℝ) * i.factorial * j.factorial = (n.factorial : ℝ) := by
    have hn := Nat.choose_mul_factorial_mul_factorial (n := n) (k := i) (by omega)
    rw [show n-i = j by omega] at hn
    exact_mod_cast hn
  have hi : 0 < (i.factorial : ℝ) := by positivity
  have hj : 0 < (j.factorial : ℝ) := by positivity
  have hn : 0 < (n.factorial : ℝ) := by positivity
  field_simp
  linear_combination x * hh

theorem steps_terms (r : Regular L) (s : Regular K) (hf : Continuous f)
    (u : S → ℝ) (n : ℕ) :
    steps (L+K) n f u / n.factorial = ∑ ij ∈ antidiagonal n,
      steps L ij.1 (fun x => steps K ij.2 f x / ij.2.factorial) u / ij.1.factorial := by
  rw [steps_binomial r s hf,Finset.sum_div]
  refine sum_congr rfl fun ij hij => ?_
  rw [r.steps_div _ (s.steps_ct _ hf)]
  exact fact_choose (Finset.mem_antidiagonal.mp hij) _

end
end Selection

