module
public import OnePool.Exact

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}

def soft (z : ℝ) : Rate Bool :=
  fun f => fair.E fun y => f fun c => 1 + bit y * (bit c * z)

theorem message_soft {j : Fin k} (hj : j ∈ I) (μ : Fin k → Belief) :
    message (hard I) μ j =
      fun f => inputs μ fun p => soft (prediction (I.erase j) p) f := by
  funext f
  refine congrArg (inputs μ) (funext fun p => ?_)
  change hard I (fun W => f (slice W p j)) = _
  rw [hard_apply]
  exact fair.eq (fun y => congrArg f (funext (sign_slice hj p y)))

theorem soft_cost (z : ℝ) (x : Bool) : soft z (fun v => phi (v x)) = divFair z := by
  have he : soft z (fun v => phi (v x)) = divFair (bit x * z) := by
    cases x <;> simp [soft,fair_E,divFair,bit,sub_eq_add_neg,add_comm]
  rw [he]
  cases x <;> simp [bit,divFair_neg]

theorem message_cost {j : Fin k} (hj : j ∈ I) (μ : Fin k → Belief) (p : Bias) :
    known p (message (hard I) μ j) = info (I.erase j) 1 μ := by
  simp only [known,message_soft hj,soft_cost,info,one_mul,Selection.Dist.const]

theorem info_by_size (I : Finset (Fin k)) (x : Belief) (hz : |a| ≤ 1) :
    info I a (common k x) = info univ a (common I.card x) := by
  have h := info_series I (common k x) hz
  have h' := info_series univ (common I.card x) hz
  simp only [common,prod_const,card_univ,Fintype.card_fin] at h h'
  exact h.unique h'

/-- Conditional entropy of a parity of j bits in nats. -/
def parityEntropy (x : Belief) (j : ℕ) := log 2 - info univ 1 (common j x)

@[simp] theorem parity_zero (x : Belief) : parityEntropy x 0 = 0 := by
  unfold parityEntropy info
  simp only [prediction,Finset.univ_eq_empty,prod_empty,one_mul,divFair_one]
  rw [(inputs_mean _).const,sub_self]

theorem check_div (I : Finset (Fin k)) (x : Belief) :
    H (hard I) (common k x) = log 2 - parityEntropy x I.card := by
  rw [hard_info,info_by_size I x (by simp : |(1:ℝ)| ≤ 1),parityEntropy]
  ring

theorem single_div {j : Fin k} (hj : j ∈ I) (x : Belief) (p : Bias) :
    known p (message (hard I) (common k x) j) = log 2 - parityEntropy x (I.card-1) := by
  rw [message_cost hj,info_by_size _ x (by simp : |(1:ℝ)| ≤ 1),
    card_erase_of_mem hj,parityEntropy]
  ring


end
end OnePool
