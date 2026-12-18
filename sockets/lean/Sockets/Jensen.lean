module
public import Sockets.Edge

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {a b d t : ℝ} {K : Rate (Config Q k)}
  {L : Rate Q} {p q : Dist Q} {u : Fin k → Dist Q} {i j : Fin k}
  {μ ν : Fin k → Trial Q} {ρ σ : Trial Q} {X : Type} [TopologicalSpace X]

variable {m : ℕ} {w : ℕ → Fin k → Trial Q}

def gridVec (p : Dist Q) (m : ℕ) (w : ℕ → Fin k → Trial Q) (i : Fin k) :=
  gridLaw p m fun j => w j i

theorem gridLine (l : Chan K b) (p : Dist Q) (m : ℕ) [NeZero m]
    (w : ℕ → Fin k → Trial Q) (μ : Fin k → Trial Q) :
    ((m:ℝ)+1) * edgeLine K μ (gridVec p (m+1) w) =
      (m:ℝ) * edgeLine K μ (gridVec p m w) + edgeLine K μ (w m) := by
  simp only [edgeLine,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => gridLaw_succ p m (fun j => w j i) (message_chan l μ i).gain_ct

theorem grid_H_sum (l : Chan K b) (p : Dist Q)
    (hu : ∀ i, Ascending fun j => w j i) (m : ℕ) :
    (m:ℝ) * H K (gridVec p m w) ≤ ∑ j ∈ range m, H K (w j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hz : m = 0
    · have hx : gridVec p 1 w = w 0 := funext fun _ => gridLaw_one p _
      simp [hz,hx]
    let : NeZero m := ⟨hz⟩
    have hl : Ordered (gridVec p m w) (gridVec p (m+1) w) :=
      fun i => ((hu i).prefix p m).1
    have hr : Ordered (gridVec p (m+1) w) (w m) := fun i => ((hu i).prefix p m).2
    have he := gridLine l p m w (gridVec p (m+1) w)
    rw [edgeLine_self l] at he
    have h1 := mul_le_mul_of_nonneg_left (H_tangent l (Or.inr hl))
      (show 0 ≤ (m:ℝ) by positivity)
    have h2 := H_tangent l (Or.inl hr)
    rw [sum_range_succ,Nat.cast_succ]
    linarith

theorem grid_H (l : Chan K b) (p : Dist Q)
    (hu : ∀ i, Ascending fun j => w j i) (m : ℕ) [NeZero m] :
    H K (gridVec p m w) ≤ grid m (fun j => H K (w j)) := by
  rw [grid,le_div_iff₀ (cast_pos m),mul_comm]
  exact grid_H_sum l p hu m
end
end Sockets

