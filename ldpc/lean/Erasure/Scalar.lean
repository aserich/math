module
public import Erasure.Local

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {q t : ℕ → ℝ}
variable {k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {ε : Fin d → ℝ} {μ : Belief}

/-- The gap to a perfectly reliable report seen in moment i. -/
def loss (μ : Belief) (i : ℕ) := 1 - moment μ i

theorem loss_weight (μ : Belief) : Weight (loss μ) := by
  have he (i) : av μ (fun p => rem (mag p) i) = loss μ i := by
    unfold rem loss moment
    rw [(av_mean μ).sub continuous_const (g := fun p => mon i (mag p)) (mag_ct.pow _),
      (av_mean μ).const]
  rw [← funext he]
  exact wt (av_mean μ) mag_ct mag_bound

def corners (μ : Belief) := Supports (av μ) {p | exactSign |mag p|}

def eraseLaw (h : x ∈ Probability) := out fair (localTest (bec h))

theorem erasure_corners (h : x ∈ Probability) : corners (eraseLaw h) := by
  intro g hg he
  rw [eraseLaw,bec_out h hg]
  have ha (u : Bool) : 0 ≤ g (atom u) := he _ (show exactSign |mag (atom u)| by
    right;simp [mag,Selection.Dist.atom_E])
  exact add_nonneg (mul_nonneg h.1 (he _ (by left;simp)))
    (mul_nonneg (by linarith [h.2]) (add_nonneg (ha _) (ha _)))

theorem erasure_loss (h : x ∈ Probability) (i : ℕ) : loss (eraseLaw h) i = x := by
  rw [loss,moment,eraseLaw,bec_out h (g := fun p => mon i (mag p)) (mag_ct.pow _)]
  have he (u : Bool) : mon i (mag (atom u)) = 1 := by
    cases u <;> simp [mon,mag,Selection.Dist.atom_E,bit,pow_mul]
  simp [he,show mon i 0 = 0 by simp [mon]]
  ring

theorem predict_corners (I : Finset (Fin k)) (p : Fin k → Bias)
    (hu : ∀ i, exactSign |mag (p i)|) : exactSign |prediction I p| := by
  simp only [prediction,abs_prod]
  by_cases h : ∃ i ∈ I, |mag (p i)| = 0
  · obtain ⟨i,hi,he⟩ := h
    exact Or.inl (prod_eq_zero hi he)
  exact Or.inr (prod_eq_one fun i hi => (hu i).resolve_left fun he => h ⟨i,hi,he⟩)

def count (w : Fin k → Fin m) (r : Fin m) := (atCheck w r).card

/-- Mean erasure probability attached to a uniform check socket. -/
def missed (w : Fin k → Fin m) (x : ℝ) :=
  (∑ j, (1 - (1-x)^(count w (w j)-1))) / k

def inputsAt (w : Fin k → Fin m) (z : Fin k × (Fin k → Bias)) :=
  |prediction ((atCheck w (w z.1)).erase z.1) z.2|

variable [NeZero k]

def scan (μ : Belief) (k : ℕ) [NeZero k] :=
  pair (draw (Selection.Dist.uniform (Fin k)) id) (batch (av μ) k)

theorem scan_mean (μ : Belief) : Mean (scan μ k) :=
  (draw_mean _ _).pair ((av_mean μ).iid k)

omit [NeZero k] in
theorem inputsAt_ct (w : Fin k → Fin m) : Continuous (inputsAt w) :=
  continuous_prod_of_discrete_left.mpr fun j => (prediction_ct ((atCheck w (w j)).erase j)).abs

omit [NeZero k] in
theorem inputsAt_range (w : Fin k → Fin m) (z : Fin k × (Fin k → Bias)) :
    inputsAt w z ∈ Probability :=
  ⟨abs_nonneg _,prediction_bound _ _⟩


theorem decode_curve (μ : Belief) (w : Fin k → Fin m) (i : ℕ) :
    curve (scan μ k) (inputsAt w) i = missed w (loss μ i) := by
  rw [curve,scan,pair,draw,Selection.Dist.uniform_E]
  unfold missed
  rw [Fintype.card_fin]
  apply congrArg (· / (k:ℝ))
  refine sum_congr rfl fun j _ => ?_
  let I := (atCheck w (w j)).erase j
  have he (p : Fin k → Bias) : rem (inputsAt w (id j,p)) i = 1 - mon i (prediction I p) := by
    simp [rem,inputsAt,mon,I,pow_mul]
  have hc : Continuous fun p => mon i (prediction I p) := (prediction_ct I).pow _
  have hs : I.card = count w (w j) - 1 := card_erase_of_mem (check_mem.mpr rfl)
  have ht := input_moment I (common k μ) i
  simp only [inputs,common,tensor_same,prod_const,hs] at ht
  simp only [he]
  rw [((av_mean μ).iid k).sub continuous_const hc,((av_mean μ).iid k).const,ht,loss,sub_sub_cancel]

theorem incoming_rule (μ : Belief) (w : Fin k → Fin m) :
    TrialRule (corners μ) (incoming w μ) (fun i => missed w (loss μ i)) := by
  have he : incoming w μ = noise (scan μ k) (inputsAt w) := rfl
  rw [he,← funext (decode_curve μ w)]
  apply trial_noise (scan_mean μ) (inputsAt_ct w) (inputsAt_range w)
  intro h
  have hd : Supports (draw (Selection.Dist.uniform (Fin k)) id) Set.univ := (draw_mean (Selection.Dist.uniform (Fin k)) id).pos
  have ht : Supports (batch (av μ) k) {p | ∀ i, exactSign |mag (p i)|} :=
    Supports.batch_s h (av_mean μ).toRegular k
  apply Supports.mono (Supports.pair hd ht ((av_mean μ).iid k).toRules)
  exact fun z hz => predict_corners ((atCheck w (w z.1)).erase z.1) z.2 hz.2

end
end OnePool.Erasure
