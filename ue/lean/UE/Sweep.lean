module
public import UE.Gradients

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ} {F G : ℕ → ℝ}

def liftStep (k h : ℕ) (p a b : ℝ) :=
  a + (p^k + tilt k p * ((b-a)/h - p))

theorem lift_translate (k h : ℕ) (p a b t : ℝ) :
    liftStep k h p (a+t) (b+t) = liftStep k h p a b + t := by unfold liftStep; ring

theorem lift_le (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ h) (hh : 0 < h)
    (hu : a ≤ t) (hv : b ≤ r) : liftStep k h p a b ≤ liftStep k h p t r := by
  have ht := tilt_mem k hp
  have hw : (tilt k p) / h ≤ 1 := (div_le_one (by positivity)).mpr
    (ht.2.trans (by exact_mod_cast hk))
  have hl := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hu)
  have hr := mul_nonneg (div_nonneg ht.1 (Nat.cast_nonneg (α := ℝ) h)) (sub_nonneg.mpr hv)
  unfold liftStep
  simp only [div_eq_mul_inv] at *
  linarith only [hl,hr]

def sweep (D : ℕ) (F : ℕ → ℝ) (j : ℕ) := (∑ i ∈ range D, F (j+i)) / D

theorem sweep_le (hfg : ∀ i, F i ≤ G i) (D j : ℕ) : sweep D F j ≤ sweep D G j :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => hfg _) (by positivity)

theorem sweep_bounds (hD : 0 < D)
    (hf : ∀ i ∈ range D, F (j+i) ∈ Set.Icc a b) :
    sweep D F j ∈ Set.Icc a b := by
  have hs : (0:ℝ) < D := by positivity
  rw [sweep,Set.mem_Icc,le_div_iff₀ hs,div_le_iff₀ hs]
  constructor
  · simpa [mul_comm] using sum_le_sum (s := range D) (fun i hi => (hf i hi).1)
  · simpa [mul_comm] using sum_le_sum (s := range D) (fun i hi => (hf i hi).2)

theorem sweep_step (hD : 0 < D) (hf : ∀ i, F i ∈ Set.Icc (0:ℝ) 1)
    (j h : ℕ) : sweep D F (j+h) ≤ sweep D F j + h / (D:ℝ) := by
  have he (j) : sweep D F (j+1) ≤ sweep D F j + 1 / D := by
    rw [sweep,sweep,← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hl := sum_range_succ' (fun i => F (j+i)) D
    rw [sum_range_succ] at hl
    simp only [Nat.add_zero,← Nat.add_assoc] at hl
    rw [show (∑ i ∈ range D, F (j+1+i)) = ∑ i ∈ range D, F (j+i+1) from
      sum_congr rfl fun i _ => by rw [Nat.add_right_comm]]
    linarith only [hl,(hf j).1,(hf (j+D)).2]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc,Nat.cast_succ,add_div]
    linarith only [ih,he (j+h)]

theorem sweep_support (hD : 0 < D) (hv : ∀ i, G i - F i ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i, p^k + tilt k p * ((F (i+h)-F i)/h - p) ≤ G (i+h)-F (i+h)) (j : ℕ) :
    liftStep k h p (sweep D F j) (sweep D F (j+h)) ≤ sweep D G j + h / (D:ℝ) := by
  have hh : ∀ i, p^k + tilt k p * ((F (j+h+i)-F (j+i))/h - p) ≤
      G (j+h+i)-F (j+h+i) := fun i => by rw [Nat.add_right_comm j h];exact hs _
  have hx := sum_le_sum (s := range D) fun i _ => hh i
  simp only [sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    ← Finset.sum_div] at hx
  have hl := sweep_step (F := fun i => G i-F i) hD hv j h
  simp only [sweep,sum_sub_distrib] at hl
  have hr := div_le_div_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) D)
  have he : (D:ℝ) * (D:ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  simp only [sweep,liftStep,div_eq_mul_inv] at hl hr ⊢
  linarith only [hl,hr,congrArg (fun z => z * (p^k-tilt k p*p)) he]

end
end UE

