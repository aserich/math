module
public import Robustness.Upper
public import Robustness.ScaleLimit

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Change coordinates back to the data shown to the decoder.
The event compares every feasible array with the planted array. -/
variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {C : Joint V D} {B : Finset V} {lo hi : ℝ} {w z p : Tuple V I → ℝ}

def Secure (p w : Tuple V I → ℝ) (lo : ℝ) : Prop :=
  Statement.admissible p ∧ ∀ z, Statement.admissible z → z ≠ p →
    lo * (∑ e, |z e - p e|) < ∑ e, (p e-z e) * w e

def Bracket (r : V) (σ : Orders V I) (w : Tuple V I → ℝ) (B : Finset V) (lo hi : ℝ) : Prop :=
  let p := Statement.planted r σ
  Secure p w lo ∧ ∃ i j : I, i ≠ j ∧
    let z := plan σ (switched r B i j)
    Statement.admissible z ∧ z ≠ p ∧ (∑ e, |z e - p e|) = 4 ∧
    (∑ e, (p e - z e)*w e) < 4*hi

omit [DecidableEq I] in
theorem distance_inv (σ : Orders V I) (z p : Tuple V I → ℝ) :
    distance (plan σ z) (plan σ p) = distance z p :=
  Equiv.sum_comp (MultiView.Many.reindex σ) (fun e => |z e - p e|)

omit [DecidableEq I] in
theorem value_sub (w z p : Tuple V I → ℝ) :
    (∑ e, (p e - z e)*w e) = value w p - value w z := by
  simp only [sub_mul,sum_sub_distrib,value]

omit [LinearOrder V] [Fintype I] in
theorem same_truth (r : V) (σ : Orders V I) :
    Statement.planted r σ = plan σ (truth r) := by
  funext e
  simp only [plan,truth,Statement.planted,funext_iff,MultiView.Many.reindex,
    Equiv.coe_fn_mk,MultiView.Many.diag]

theorem secure_display (r : V) (σ : Orders V I)
    (win : Protected r w lo) : Secure (Statement.planted r σ) (plan σ w) lo := by
  rw [same_truth]
  have hp := relabel σ (diagonal_rows r)
  refine ⟨⟨hp.nonneg,hp.rows⟩,?_⟩
  intro z hz hne
  have hn : plan (inverse σ) z ≠ truth r :=
    fun e => hne ((plan_inverse σ z).symm.trans (congrArg (plan σ) e))
  have hw := win _ (relabel (inverse σ) ⟨hz.1,hz.2⟩) hn
  rw [← value_inv σ _ (truth r),← value_inv σ _ (plan (inverse σ) z),
    ← distance_inv σ,plan_inverse] at hw
  rw [value_sub]
  exact hw

theorem bracket_display (r : V) (σ : Orders V I) (hl : B.Nonempty) (hr : B ≠ univ)
    (win : Protected r w lo) (alt : NearSwap r w B hi) :
    Bracket r σ (plan σ w) B lo hi := by
  obtain ⟨i,j,hij,gap⟩ := alt
  refine ⟨secure_display r σ win,i,j,hij,?_⟩
  have hd := (distance_inv σ _ _).trans (switch_distance r hl hr hij)
  have hz := relabel σ (switch_rows r B i j)
  dsimp only
  rw [same_truth,value_sub,value_inv,value_inv]
  refine ⟨⟨hz.nonneg,hz.rows⟩,fun e => ?_,hd,gap⟩
  rw [e] at hd
  norm_num [distance] at hd

theorem same_score (σ : Orders V I) (hc : C.PosDef)
    (x : EuclideanSpace ℝ (Input V I D)) :
    Statement.score C (display σ (synth I C *ᵥ x.ofLp)) =
      plan σ (weight (observed (Raw.generation I C) (pairs (Raw.normalized C)) x)) := by
  change linear (Raw.coefficients C) (display σ (synth I C *ᵥ x.ofLp)) = _
  rw [← Raw.same_objective hc,Raw.standardize_display,← Raw.draw_eq]
  rfl


end
end RowLP.Stability

