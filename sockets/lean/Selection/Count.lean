module
public import Selection.Conditional

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

theorem pow_shift (m : ℝ) (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * m^(n+1) / (n+1).factorial =
      m * (m^n / n.factorial) := by
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ',mul_div_mul_left _ _ (by positivity),
    mul_div_assoc]

theorem poisson_first (m : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ) * m^n / n.factorial) (m * exp m) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,Nat.cast_zero,zero_mul,zero_div,sub_zero,pow_shift]
  exact (exp_series m).mul_left m

theorem poisson_second (m : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)^2 * m^n / n.factorial) ((m+m^2)*exp m) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,sub_zero]
  have h := ((poisson_first m).add (exp_series m)).mul_left m
  rw [show (m + m ^ 2) * exp m = m * (m * exp m + exp m) by ring]
  refine h.congr_fun fun n => ?_
  rw [sq,mul_assoc, mul_div_assoc,pow_shift]
  push_cast
  ring

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

/-- Change bound for a single additional mark. The starting vector may
    contain any number of previous marks. -/
def Insertion (f : (S → ℝ) → ℝ) (a b D : ℝ) : Prop :=
  ∀ u, 0 ≤ u → ∀ v ∈ box S a b, |f (u * v) - f u| ≤ D

variable {D : ℝ}

theorem Insertion.word_bound (h : Insertion f a b D) (ha : 0 ≤ a)
    (hu : 0 ≤ u) {d : ℕ} (w : Fin d → S → ℝ) (hw : ∀ i, w i ∈ box S a b) :
    |f (u * word w) - f u| ≤ D * d := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    have hv : 0 ≤ w 0 := fun i => ha.trans (hw 0 i).1
    have hh := ih (mul_nonneg hu hv) (Fin.tail w) fun j => hw j.succ
    have he : word w = w 0 * word (Fin.tail w) := by
      exact (congrArg word (Fin.cons_self_tail w).symm).trans (word_cons _ _)
    rw [he,← mul_assoc,Nat.cast_succ,mul_add,mul_one]
    exact (abs_sub_le _ (f (u*w 0)) _).trans (add_le_add hh (h _ hu _ (hw 0)))

variable [Fintype S]

theorem Marked.raw_count (r : Marked L a b) (hf : Growth f) (u : S → ℝ)
    {w : ℕ → ℝ} {M : ℝ} (hs : HasSum (fun n : ℕ => w n * mass L ^ n / n.factorial)
      (M * exp (mass L)))
    (hw : ∀ d (x : Fin d → S → ℝ), (∀ i, x i ∈ box S a b) → |f (u * word x)| ≤ w d) :
    |raw L f u| ≤ M := by
  have hh (n : ℕ) :
      ‖series L f u n‖ ≤ w n * mass L ^ n / n.factorial := by
    rw [Real.norm_eq_abs,series,abs_div,abs_of_nonneg (show 0 ≤ (n.factorial:ℝ) by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hx := Supports.bound (Supports.batch_s r.slab r.toRegular n)
      (r.batch_reg n).toRules (f := fun x => f (u*word x))
      (hf.ct.comp (continuous_const.mul (word_ct n))) (hw n)
    rwa [mass_batch r.toRules] at hx
  have h0 := (r.series_sm hf u).norm
  have he := (norm_tsum_le_tsum_norm h0).trans (le_of_tendsto_of_tendsto
    h0.hasSum hs (Eventually.of_forall fun s => sum_le_sum fun i _ => hh i))
  rw [raw,abs_mul,abs_of_pos (exp_pos _),evolve,← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq (by
    rw [mul_left_comm,← exp_add,neg_add_cancel,exp_zero,mul_one])

theorem Marked.raw_shift (r : Marked L a b) (hf : BTest f)
    (h : Insertion f a b D) (hu : 0 ≤ u) :
    |raw L f u - f u| ≤ D * mass L := by
  have hs := (poisson_first (mass L)).mul_left D
  have h' : HasSum (fun n : ℕ => (D * n) * mass L^n / n.factorial)
      (D * mass L * exp (mass L)) := by
    simp only [mul_assoc,mul_div_assoc] at hs ⊢
    exact hs
  have he := r.raw_count (hf.sub (bt_const (f u))).growth u h'
    (fun _ x hx => h.word_bound r.floor hu x hx)
  rwa [r.raw_sub hf.growth (growth_const _),r.raw_const] at he

theorem Marked.raw_shift_sq (r : Marked L a b) (hf : BTest f)
    (h : Insertion f a b D) (hu : 0 ≤ u) :
    raw L (fun v => (f v - f u)^2) u ≤ D^2 * (mass L + mass L^2) := by
  have hs := (poisson_second (mass L)).mul_left (D^2)
  have h' : HasSum (fun n : ℕ => (D^2 * (n:ℝ)^2) * mass L^n / n.factorial)
      (D^2 * (mass L + mass L^2) * exp (mass L)) := by
    simp only [mul_assoc,mul_div_assoc] at hs ⊢
    exact hs
  refine (le_abs_self _).trans (r.raw_count (hf.sub (bt_const (f u))).sq.growth u h' ?_)
  intro d x hx
  rw [abs_of_nonneg (sq_nonneg _),← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.word_bound r.floor hu x hx) _

end
end Selection

