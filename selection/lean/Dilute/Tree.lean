module
public import Dilute.Unique
public import Selection.GraphThreshold

/-! The tree input for the two-state uniqueness comparison. We state it
in posterior coordinates. A child likelihood is averaged over a binary
symmetric crossover; there is no variational or graph hypothesis here. -/
@[expose] public section
open Real Finset Filter Topology
noncomputable section
namespace Selection.Dilute
variable {x a t d : ℝ} {μ : Trial Bool}

def child (e : ℝ) (x : Dist Bool) (i : Bool) :=
  2 * ((1-e)*x i + e*x (!i))

def broadcast (d e : ℝ) (μ : Trial Bool) : Prop :=
  Bary prior μ ∧ ∀ f, Continuous f →
    av μ f = exp (-d) * ∑' n : ℕ, d^n * (batch (av μ) n fun y =>
      weighted prior f (fun i => prior i * ∏ j, child e (y j) i)) / n.factorial

/-- External uniqueness clause of Yu and Polyanskiy, Corollary 3,
specialized to Poisson offspring, no survey and crossover e. -/
def YuPolyanskiy (d e : ℝ) : Prop :=
  ∀ μ ν : Trial Bool, broadcast d e μ → broadcast d e ν →
    μ ≠ pureLaw prior → ν ≠ pureLaw prior → μ = ν

theorem child_eq (a : ℝ) (x : Dist Bool) : child ((1-a)/2) x = mark a (mag x) := by
  ext i
  cases i <;> simp [child,mark,mag] <;> linarith [total_one x]

theorem batch_scale {Q : Type} [Fintype Q] (μ : Trial Q) (d : ℝ) (n : ℕ)
    (f : (Fin n → Dist Q) → ℝ) :
    batch (d • av μ) n f = d^n * batch (av μ) n f := by
  induction n with
  | zero => simp [batch]
  | succ n ih =>
    simp only [batch,Pi.smul_apply,smul_eq_mul,ih,av_left,pow_succ']
    ring

theorem broadcast_iff (ha : |a| ≤ 1) (hd : 0 ≤ d) :
    Fixed prior (W a) (d/2) μ ↔ broadcast d ((1-a)/2) μ := by
  have he : messages (d/2) (W a) μ = push (d • av μ) (fun x => child ((1-a)/2) x) := by
    funext f
    simp only [incoming,push,child_eq,Pi.smul_apply,smul_eq_mul]
    ring
  have h0 (hm : Bary prior μ) (c : Bool) :
      messages (d/2) (W a) μ (fun w => 1-w c) = 0 := by
    have hm' : av μ mag = 0 := by
      unfold mag
      rw [av_sub μ (Dist.continuous_apply true) (Dist.continuous_apply false),hm,hm,fair,fair,sub_self]
    rw [incoming]
    have hmag : Continuous (fun x => a * mag x) := continuous_const.mul mag_ct
    cases c <;> simp only [mark,↓reduceIte,Bool.false_eq_true] <;>
      rw [av_sub μ continuous_const (by fun_prop (disch := assumption)),av_const]
    · rw [av_sub μ continuous_const hmag,av_const,av_left,hm'];ring
    · rw [av_add μ continuous_const hmag,av_const,av_left,hm'];ring
  have hv := messages_valid (by norm_num) (bounded ha) (show 0 ≤ d/2 by positivity) μ
  have hc (hm : Bary prior μ) (f : Dist Bool → ℝ) (hf : Continuous f) :
      av (response prior (W a) (d/2) 0 μ) f =
      exp (-d) * ∑' n : ℕ, d^n * (batch (av μ) n fun y =>
        weighted prior f (fun i => prior i * ∏ j, child ((1-a)/2) (y j) i)) / n.factorial := by
    rw [response,zero_add,hv.update_test prior hf,← cloud_eq,cloud]
    have hm0 : messages (d/2) (W a) μ (fun _ => 1) = d := by
      change mass (messages (d/2) (W a) μ) = _
      rw [messages_mass]; norm_num
    simp only [hm0,h0 hm,exp_zero,mul_one]
    rw [he]
    simp only [batch_push,batch_scale,Function.comp_def]
  constructor
  · intro hm
    have hf := (fixed_iff (bounded ha) (by norm_num) (by positivity)).mp hm
    exact ⟨hm.1,fun f h => by simpa only [hf] using hc hm.1 f h⟩
  rintro ⟨hm,hf⟩
  refine (fixed_iff (bounded ha) (by norm_num) (by positivity)).mpr (av_ext fun f h => ?_)
  exact (hc hm f h).trans (hf f h).symm

theorem pure_value (a t : ℝ) : value prior (W a) t 0 (pureLaw prior) = 0 := by
  have hs : mag prior = 0 := by rw [mag,fair,fair];ring
  have he : messages t (W a) (pureLaw prior) = (2*t) • Selection.point 1 := by
    ext f
    simp only [incoming,av_pure,hs,Pi.smul_apply,smul_eq_mul,Selection.point]
    exact congrArg (fun v => 2*t*f v) (funext fun i => by cases i <;> simp [mark])
  have hg : energy (W a) (pureLaw prior) = 0 := by
    simp [energy,pair,batch,hs,phi]
  rw [value,zero_add,he,cost,cloud_eq,observe_dummy _ growth_score.ct,hg]
  simp [score,total_dist]
