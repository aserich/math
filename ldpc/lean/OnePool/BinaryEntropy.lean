module
public import OnePool.Channels

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}

/-- Shannon entropy of one bit, in nats. The convention for 0 log 0
    is automatic. -/
def hNat (t : ℝ) := -(t * log t) - (1-t) * log (1-t)

theorem log_half (t : ℝ) : t / 2 * log (t/2) = t / 2 * (log t - log 2) := by
  by_cases h : t = 0
  · simp [h]
  rw [Real.log_div h (by norm_num)]

theorem fair_identity (t : ℝ) : hNat ((1+t)/2) = log 2 - divFair t := by
  unfold hNat divFair phi
  rw [show 1-(1+t)/2 = (1-t)/2 by ring,log_half,log_half]
  ring

def h (x : Belief) (j : ℕ) :=
  batch (av x) j (fun p => hNat ((1+∏ i, mag (p i))/2)) / log 2

theorem h_eq (x : Belief) (j : ℕ) : h x j = parityEntropy x j / log 2 := by
  have hc : Continuous fun p : Fin j → Bias => divFair (prediction univ p) :=
    divFair_ct.comp (prediction_ct _)
  have he (p : Fin j → Bias) :
      hNat ((1+∏ i, mag (p i))/2) = log 2 - divFair (prediction univ p) :=
    fair_identity _
  simp only [h,he,parityEntropy,info,inputs,common,tensor_same,one_mul]
  have hm := (av_mean x).iid j
  rw [hm.sub (continuous_const (y := log 2)) hc,hm.const]

@[simp] theorem h_zero (x : Belief) : h x 0 = 0 := by simp [h_eq]

def adjust (x : Belief) (j : ℕ) := ((j:ℝ)-1)*h x j - j*h x (j-1)

theorem adjust_eq (x : Belief) (j : ℕ) : adjust x j = correction x j / log 2 := by
  rw [adjust,correction,h_eq,h_eq]
  ring


end
end OnePool
