module
public import Occupy.LawStatement

@[expose] public section
namespace Occupy.Statement
open Real Finset Filter Topology
open scoped Classical
noncomputable section

/-- All bijections between the two labelled socket sets. -/
abbrev Matching (n m d k : ℕ) := (Fin n × Fin d) ≃ (Fin m × Fin k)

/-- Each socket is counted separately, including multiple incidences. -/
def socketSolutions {n m d k : ℕ} (r : ℕ) (e : Matching n m d k) :=
  ((univ.filter (fun x : Fin n → Bool => ∀ j : Fin m,
    (univ.filter (fun i : Fin k => x (e.symm (j,i)).1 = true)).card = r)).card : ℝ)

def chance (r s d n m : ℕ) (p : ℝ → Prop) :=
  let U := (univ : Finset (Matching n m d (r+s)))
  ((U.filter (fun e => p (socketSolutions r e))).card : ℝ) / U.card

theorem socket_eq {r s d : ℕ} (X : Batch r s d) (e : Wire X) :
    socketSolutions r e = Z X e := by
  unfold socketSolutions Z sol
  congr 2
  ext x
  simp only [mem_filter,in_masks,deliver,pop]
  rfl

theorem chance_eq {r s d : ℕ} (X : Batch r s d) (p : ℝ → Prop) :
    chance r s d X.n X.m p = prob univ (fun e => p (Z X e)) := by
  rw [prob_card]
  unfold chance
  simp only [socket_eq X]

/-- The uniform configuration model, along exactly the same sizes as the
    simple incidence model. The first conclusion rules out empty samples. -/
theorem configuration (r s d : ℕ) (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) (hd : 2 ≤ d) :
    (sizes r s d).NeBot ∧
    (∀ᶠ n in sizes r s d, Nonempty (Matching n (d*n/(r+s)) d (r+s))) ∧
    ((d:ℝ) < cutoff r s → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => chance r s d n (d*n/(r+s))
        (fun z => 0 < z ∧ |log z / n - entropy r s d| < ε)) (sizes r s d) (𝓝 1)) ∧
    (cutoff r s < d →
      Tendsto (fun n => chance r s d n (d*n/(r+s)) (fun z => 0 < z))
        (sizes r s d) (𝓝 0)) := by
  let P : Params r s d := ⟨hr,hs,hk,hd⟩
  refine ⟨indices_ne P,indices_pass P (p := fun n m => Nonempty (Matching n m d (r+s)))
    (Eventually.of_forall fun X => ⟨Fintype.equivOfCardEq
      ((left_ports X).trans (right_ports X).symm)⟩),?_,?_⟩
  · intro h ε hε
    refine index_limit P (fun n m => chance r s d n m
      (fun z => 0 < z ∧ |log z / n - entropy r s d| < ε)) ?_
    exact (wiring_below P h hε).congr fun X => (chance_eq X _).symm
  intro h
  refine index_limit P (fun n m => chance r s d n m (fun z => 0 < z)) ?_
  exact (no_solution_high P h).congr fun X => (chance_eq X _).symm

end
end Occupy.Statement

