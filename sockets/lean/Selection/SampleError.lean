module
public import Selection.Factorization

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}

def jointErr (w : Fin d → Fin n) (q : Dist (Config Q n)) := ∑ y, cellErr w y q
def factorError (Q : Type) [Fintype Q] (d : ℕ) (δ : ℝ) :=
  Fintype.card (Config Q d) * ((d:ℝ) * δ)

theorem jointErr_nn (w : Fin d → Fin n) (q : Dist (Config Q n)) :
    0 ≤ jointErr w q := sum_nonneg fun _ _ => abs_nonneg _

theorem jointErr_ct (w : Fin d → Fin n) : Continuous (jointErr (Q := Q) w) :=
  continuous_finsetSum _ fun _ _ => cell_ct _ _

theorem jointErr_bound (q : Dist (Config Q n)) (w : Fin d → Fin n)
    {F : Config Q d → ℝ} (hf : ∀ y, |F y| ≤ C) :
    |q.E (fun z => F (z ∘ w)) - (productAt q w).E F| ≤ C * jointErr w q := by
  rw [← Dist.image_E q (fun z => z ∘ w) F,Dist.E,Dist.E,← sum_sub_distrib,jointErr,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hf y) (abs_nonneg _)

theorem WeakDep.factor [NeZero n] (h : WeakDep ρ δ) (d : ℕ) :
    (tuples n d).E (fun w => av ρ (jointErr w)) ≤ factorError Q d δ := by
  have he (w : Fin d → Fin n) : av ρ (jointErr w) = ∑ y, av ρ (cellErr w y) :=
    av_sum univ (f := fun q y => cellErr w y q) (fun _ _ => cell_ct _ _)
  simp only [he]
  rw [(tuples n d).sum univ (fun w y => av ρ (cellErr w y))]
  refine (sum_le_sum fun y _ => h.cell y).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,factorError,le_refl]

theorem WeakDep.average_factor [NeZero n] (h : WeakDep ρ δ) (d : ℕ) :
    av ρ (fun q => (tuples n d).E fun w => jointErr w q) ≤ factorError Q d δ := by
  rw [(av_reg ρ).average (tuples n d) (w := jointErr) jointErr_ct]
  exact h.factor d

theorem average_jointErr_ct [NeZero n] (d : ℕ) :
    Continuous fun q : Dist (Config Q n) => (tuples n d).E fun w => jointErr w q :=
  Dist.continuous_E continuous_const jointErr_ct

theorem small_factor (Q : Type) [Fintype Q] (d : ℕ) (h : ℝ) :
    Tendsto (fun n => factorError Q d (depError Q h n)) atTop (𝓝 0) := by
  simpa only [mul_zero] using!
    ((depError_small Q h).const_mul (d:ℝ)).const_mul (Fintype.card (Config Q d):ℝ)

theorem phi_support {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phi x - phi y ≤ log x * (x-y) := by
  have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [Real.log_div hx.ne' hy.ne',mul_sub y (x/y),mul_div_cancel₀ _ hy.ne'] at he
  unfold phi
  linarith

theorem log_in {x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc a b) :
    |log x| ≤ logJump a b := by
  have h := Real.log_le_log ha hx.1
  have k := Real.log_le_log (ha.trans_le hx.1) hx.2
  rw [logJump,abs_le]
  constructor <;> linarith [neg_le_abs (log a),le_abs_self (log b),abs_nonneg (log a),
    abs_nonneg (log b)]

theorem phi_lip {x y : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |phi x - phi y| ≤ logJump a b * |x-y| := by
  have hl (u v : ℝ) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
      phi u - phi v ≤ logJump a b * |u-v| := by
    refine (phi_support (ha.trans_le hu.1) (ha.trans_le hv.1)).trans ?_
    exact (le_abs_self _).trans (by rw [abs_mul]
                                    exact mul_le_mul_of_nonneg_right (log_in ha hu) (abs_nonneg _))
  have hr := hl y x hy hx
  rw [abs_sub_comm y] at hr
  exact abs_sub_le_iff.mpr ⟨hl x y hx hy,hr⟩

end
end Selection

