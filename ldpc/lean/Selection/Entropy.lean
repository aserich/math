module
public import Selection.Multi
public import Selection.Discrete

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q T I : Type} [Fintype S] [Fintype Q] [Fintype T] [Fintype I] [DecidableEq I]
  {p q : Dist S} {k : ℕ} {u : Fin k → Dist Q} {μ : Trial Q} {W : (Fin k → Q) → ℝ}
  {v : S → ℝ} {a s t b : ℝ} {L : Rate S}

/-- Shannon entropy in nats. The conventions of Real.log handle zero mass. -/
def entropy (p : Dist S) := -p.E (fun i => log (p i))

theorem entropy_ct : Continuous (entropy (S := S)) :=
  (continuous_finsetSum univ fun i _ => continuous_mul_log.comp (Dist.continuous_apply i)).neg

theorem E_on_support (p : Dist S) {f g : S → ℝ} (h : ∀ i, p i ≠ 0 → f i = g i) :
    p.E f = p.E g := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : p i = 0
  · rw [hi,zero_mul,zero_mul]
  rw [h i hi]

theorem image_support (p : Dist S) (f : S → T) (x : S) (h : p x ≠ 0) :
    p.image f (f x) ≠ 0 := by
  classical
  have he : p.image f (f x) = p.E (fun i => if f i = f x then 1 else 0) := by
    change p.E _ = _
    apply p.eq
    intro i
    split <;> simp_all
  rw [he,Dist.E]
  apply ne_of_gt
  exact sum_pos' (fun i _ => mul_nonneg (p.nn _) (by split <;> simp))
    ⟨x,mem_univ _,by simpa using lt_of_le_of_ne (p.nn x) (Ne.symm h)⟩

theorem entropy_le (h : ∀ x, p x ≠ 0 → q x ≠ 0) :
    entropy p ≤ -p.E (fun x => log (q x)) := by
  have he : ∀ x, p x * log (q x) - p x * log (p x) ≤ q x - p x := by
    intro x
    by_cases hz : p x = 0
    · simp [hz]
    have hp := lt_of_le_of_ne (p.nn x) (Ne.symm hz)
    have hq := lt_of_le_of_ne (q.nn x) (Ne.symm (h x hz))
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
    rw [log_div hq.ne' hp.ne',mul_sub,mul_sub,mul_one,mul_div_cancel₀ _ hz] at hh
    exact hh
  have hl := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_sub_distrib,sum_sub_distrib,p.one,q.one,sub_self] at hl
  exact neg_le_neg (sub_nonpos.mp hl)

/-- A finite nonnegative intensity, observed at one mark. At zero intensity
    the arbitrary fallback law always has zero weight. -/
def tilted (p : Dist S) (v : S → ℝ) := posterior p ((p : S → ℝ) * v)

theorem tilted_mul (p : Dist S) (h : 0 ≤ v) (x : S) :
    p.E v * tilted p v x = p x * v x := post_mul p (mul_nonneg p.nn h) x

theorem tilted_E (p : Dist S) (h : 0 ≤ v) (f : S → ℝ) :
    p.E v * (tilted p v).E f = p.E (fun x => v x * f x) := by
  simp only [Dist.E,mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [← mul_assoc,← mul_assoc,show (∑ i, p i * v i) * tilted p v i = _ from tilted_mul p h i]

/-- Joint entropy accounting for a single mark. The hypothesis also works
    for the push-forward of a tilt, without choosing regular conditionals. -/
theorem entropy_balance (h : ∀ f : S → ℝ, s * q.E f = p.E (fun x => v x * f x)) :
    p.E (fun x => phi (v x)) - phi s =
      -s * entropy q - p.E (fun x => v x * log (p x)) := by
  have he : s = p.E v := by simpa using h (fun _ => 1)
  have hc : ∀ i, s * q i = p i * v i := by
    classical
    intro i
    simpa [Dist.E,mul_ite] using h (fun x => if x = i then 1 else 0)
  have hh (i : S) : s * (q i * log (q i)) + xl s * q i =
      p i * (v i * log (v i)) + p i * (v i * log (p i)) := by
    have hx := congrArg xl (hc i)
    rw [xl_mul,xl_mul] at hx
    unfold xl at hx ⊢
    linarith
  have ht := sum_congr (s₁ := univ) rfl (fun i _ => hh i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,q.one,mul_one,sum_add_distrib] at ht
  change s * q.E (fun i => log (q i)) + xl s =
    p.E (fun i => v i * log (v i)) + p.E (fun i => v i * log (p i)) at ht
  unfold phi entropy
  rw [p.add,p.sub,p.const]
  unfold xl at ht
  linarith

theorem balance_of_tilt (p : Dist S) (hv : 0 ≤ v) :
    p.E (fun x => phi (v x)) - phi (p.E v) =
      -(p.E v) * entropy (tilted p v) - p.E (fun x => v x * log (p x)) :=
  entropy_balance (tilted_E p hv)


/-- Conditional entropy times the predictive mass. Works for every likelihood
    vector including impossible events and priors on faces of the simplex. -/
theorem weighted_entropy (p : Dist S) (hv : 0 ≤ v) :
    weighted p entropy ((p : S → ℝ) * v) =
      xl (p.E v) - p.E (fun x => xl (v x)) - p.E (fun x => log (p x) * v x) := by
  rw [weighted_eq _ _ (mul_nonneg p.nn hv)]
  change p.E v * entropy (tilted p v) = _
  have h := balance_of_tilt p hv
  unfold phi at h
  rw [p.add,p.sub,p.const] at h
  rw [p.eq (f := fun x => log (p x) * v x) (g := fun x => v x * log (p x)) (fun _ => mul_comm _ _)]
  unfold xl
  linarith

end
end Selection

