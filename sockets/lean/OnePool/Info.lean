module
public import OnePool.PowerBound

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]

/-- A common law is essential here. The degree is the size of I,
    whereas the correction for the grouped row uses k. -/
theorem info_tangent (I : Finset (Fin k)) (x y : Belief) (hz : |a| ≤ 1) :
    (∑ j, info I a (Function.update (fun _ => x) j y)) ≤
      info I a (fun _ => y) + ((k:ℝ)-1)*info I a (fun _ => x) := by
  let term (j : Fin k) (n : ℕ) := (coeff n * mon n a) *
    ∏ i ∈ I, moment (Function.update (fun _ => x) j y i) n
  have hh : HasSum (fun n => ∑ j, term j n)
      (∑ j, info I a (Function.update (fun _ => x) j y)) :=
    hasSum_sum (f := term) fun j _ => info_series I _ hz
  refine hasSum_le (fun n => ?_) hh ((info_series I _ hz).add
    ((info_series I _ hz).mul_left ((k:ℝ)-1)))
  unfold term
  rw [← mul_sum,mul_left_comm ((k:ℝ)-1),← mul_add]
  exact mul_le_mul_of_nonneg_left (term_bound I x y n)
    (mul_nonneg (coeff_pos n).le (mon_nn _ _))

/-- A binary symmetric-output experiment in mixture form. The output
    reveals the component and the noisy sign. -/
def likelihood {X : Type} (f : X → ℝ) (z : T → ℝ) (y : T × Bool) (x : X) :=
  1 + bit y.2 * z y.1 * f x

def report {X : Type} (f : X → ℝ) (ν : Selection.Dist T) (z : T → ℝ) :=
  draw (ν.prod fair) (likelihood f z)

theorem normalized {X : Type} (f : X → ℝ) (ν : Selection.Dist T) (z : T → ℝ) (x : X) :
    (ν.prod fair).E (fun y => likelihood f z y x) = 1 := by
  rw [Selection.Dist.prod_E,← ν.const 1]
  refine ν.eq fun t => ?_
  rw [fair_E]
  simp [likelihood,bit]
  ring

theorem channel {X : Type} {f : X → ℝ} (hf : ∀ x, |f x| = 1)
    (ν : Selection.Dist T) {z : T → ℝ} (hz : ∀ t, |z t| ≤ 1) :
    Block (report f ν z) 2 := by
  apply Block.drawn _ (by norm_num) _ (normalized _ _ _)
  intro y x
  have h : |bit y.2 * z y.1 * f x| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_bit,hf,mul_one,one_mul]
    exact hz _
  unfold likelihood
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]


end
end OnePool
