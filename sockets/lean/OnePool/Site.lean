module
public import OnePool.BinaryEntropy

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}
variable {A : Type} [Fintype A] [Nonempty A] {U : Fin d → Bool → Selection.Dist A}
  {v : Fin k → Fin d} {w : Fin k → Fin m}

/-- A reliability |z| and a reported sign of conditional accuracy
    (1+|z|)/2. Swapping the two reports removes the sign of z. -/
theorem magnitude (z : ℝ) : soft |z| = soft z := by
  rcases abs_cases z with hz|hz
  · rw [hz.1]
  rw [hz.1]
  funext f
  simp only [soft,fair_E]
  have he (y : Bool) : (fun c => 1 + bit y * (bit c * -z)) =
      (fun c => 1 + bit (complement y) * (bit c * z)) := by
    funext c
    simp [bit_complement]
  rw [he,he]
  exact congrArg (· / 2) (add_comm _ _)

variable [NeZero k]

/-- Draw a uniform check socket j and independent beliefs in the other
    slots of its check. Unused coordinates integrate out. -/
def incoming (w : Fin k → Fin m) (x : Belief) : Rate Bool :=
  fun f => (Selection.Dist.uniform (Fin k)).E fun j =>
    batch (av x) k fun p => soft |prediction ((atCheck w (w j)).erase j) p| f

theorem uniform_route (tag : Fin k → Unit) (i : Fin k) :
    routes tag i = Selection.Dist.uniform (Fin k) := by
  rw [routes,← lottery_full]
  apply lottery_same
  ext j
  simp [lane_mem]

theorem messages (x : Belief) (i : Fin k) :
    (ensemble v w U).received 1 (common k x) i = incoming w x := by
  have he (j) : (ensemble v w U).factors 1 (common k x) j =
      message (hard (atCheck w (w j))) (common k x) j := by
    simp [Profile.factors,ensemble]
  funext f
  rw [Profile.received,route,uniform_route,incoming]
  refine (Selection.Dist.uniform (Fin k)).eq fun j => ?_
  rw [he,message_soft (check_mem.mpr rfl)]
  simp only [common,inputs,tensor_same,magnitude]

def site (v : Fin k → Fin d) (w : Fin k → Fin m)
    (U : Fin d → Bool → Selection.Dist A) (x : Belief) (i : Fin d) :=
  remaining fair (localTest (U i) ⋆ₛ stack (fun j =>
    if i = v j then incoming w x else skipObs)) / log 2

def scoreBits (v : Fin k → Fin d) (w : Fin k → Fin m)
    (U : Fin d → Bool → Selection.Dist A) (x : Belief) :=
  ((∑ i, site v w U x i) + ∑ r, adjust x (atCheck w r).card) / d

theorem score_eq (x : Belief) : scoreBits v w U x = functional (ensemble v w U) x / log 2 := by
  have he (i) : site v w U x i =
      remaining ((ensemble v w U).prior i) ((ensemble v w U).root 1 (common k x) i) / log 2 := by
    rw [Profile.root,funext (messages x)]
    rfl
  simp only [scoreBits,he,adjust_eq,← sum_div,← add_div]
  unfold functional
  rw [div_right_comm]
  rfl


end
end OnePool
