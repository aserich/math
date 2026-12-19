module
public import Robustness.Tolerance
public import Robustness.Radius
public import RowLP.Heterogeneous

@[expose] public section
open MultiView.Many MultiView.Many.Padding MultiView.Information MultiView.Gaussian
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
noncomputable section
namespace RowLP.Width
variable {V D I : Type*} [Fintype V] [LinearOrder V] [Fintype D] [DecidableEq D]
  (o : D → V) (C : Matrix D D ℝ)

/-- The retained whitened observations only. -/
def whiten (Z : I → D → ℝ) :=
  extract o (Raw.standardize (pad o C) (fill o Z))

/-- Equation (2), summing only over coordinates belonging to each view. -/
def objective (Z : I → D → ℝ) (e : V → I) : ℝ :=
  ∑ p : Edge V, ∑ i with p.val.1 = o i, ∑ j with p.val.2 = o j,
    whiten o C Z (e p.val.1) i * (Raw.compact o C i j * whiten o C Z (e p.val.2) j)

def weightSq (p : Edge V) : ℝ :=
  ∑ j with p.val.2 = o j, ∑ i with p.val.1 = o i, (Raw.compact o C i j)^2

theorem energy_eq (hc : C.PosDef) : energy (Raw.normalized (pad o C)) = weightSq o C := by
  rw [Raw.compact_identity o hc]
  funext p
  unfold energy frob weightSq
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [dotProduct]
  split
  · next hj =>
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · next hi => simp [pairs,pad,keep,hi,hj,sq]
    · next hi => rw [zero_pair o _ p i j (fun h => hi h.1), zero_mul]
  · next hj =>
    exact sum_eq_zero fun i _ => by rw [zero_pair o _ p i j (fun h => hj h.2), zero_mul]

theorem objective_eq (hc : C.PosDef) (Y : Coord V I D → ℝ) :
    Statement.score (pad o C) Y = objective o C (extract o Y) := by
  change linear (Raw.coefficients (pad o C)) Y = _
  rw [← Raw.same_display o hc, ← Raw.same_objective (Raw.pad_positive o hc),
    Raw.compact_identity o hc]
  funext e
  rw [linear_formula]
  unfold objective
  refine sum_congr rfl fun p _ => ?_
  rw [dotProduct,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec, dotProduct, mul_sum]
  split
  · next hi =>
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split
    · next hj => simp [MultiView.Many.row,whiten,extract,pairs,pad,keep,hi,hj]
    · next hj => rw [zero_pair o _ p i j (fun h => hj h.2),zero_mul,mul_zero]
  · next hi =>
    exact sum_eq_zero fun j _ => by rw [zero_pair o _ p i j (fun h => hi h.1),zero_mul,mul_zero]

end RowLP.Width
