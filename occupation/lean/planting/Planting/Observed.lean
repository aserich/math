module
public import Planting.TwinMoment

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

open Occupy.Planting

theorem count_at (e : Statement.Matching n m d k) (hs : Simple e)
    (j : Fin m) (x : Fin n → Bool) :
  (univ.filter (fun i : Fin k => x (e.symm (j,i)).1 = true)).card =
    (univ.filter fun i => adj e i j = true ∧ x i = true).card := by
  refine card_bij (fun i _ => toNode e.symm j i) ?_ ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_,(mem_filter.mp hi).2⟩
    change flipG (adj e) j (toNode e.symm j i) = true
    rw [← reverse_adj,adj_iff]
    exact ⟨_,rfl⟩
  · exact fun _ _ _ _ h => hs.reverse _ h
  · rintro i hi
    obtain ⟨hg,hx⟩ := (mem_filter.mp hi).2
    change flipG (adj e) j i = true at hg
    rw [← reverse_adj,adj_iff] at hg
    obtain ⟨u,rfl⟩ := hg
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

/-- All naming maps have exactly the same fibre cardinality. A test of
two different prescribed counts must first be evaluated on the *same* family. -/
theorem wire_factors (e : Statement.Matching n m d k) (hs : Simple e) (r : ℕ) :
    Statement.socketSolutions r e = graphZ r (adj e) := by
  refine congrArg (Nat.cast (R:=ℝ)) (congrArg Finset.card ?_)
  ext x
  simp only [mem_filter]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  rw [count_at e hs j x]

def rel (r : ℕ) (S : Finset (Family m)) (E : Family m) :=
  factors r E / av S (factors r)

def observed (r : ℕ) (e : Statement.Matching n m d k) :=
  Statement.socketSolutions r e / av (retained n m d k) (Statement.socketSolutions r)

theorem observed_eq (X : Batch r s d) (e : Wire X) :
    observed r e = rescale X e := by
  unfold observed rescale
  rw [Statement.socket_eq X, av_congr (fun e _ => Statement.socket_eq X e)]

theorem always (r' : ℕ) (X : Batch r s d) {e : Wire X} (he : e ∈ keep X) :
    observed r' e = rel r' (families X.n X.m d (r+s)) (pack (adj e)) := by
  have hh (e : Wire X) (he : e ∈ keep X) :
      Statement.socketSolutions r' e = factors r' (pack (adj e)) :=
    (wire_factors e (mem_retained.mp he).1 r').trans (factor_count (mem_retained.mp he).2)
  change _ / av (keep X) _ = _
  rw [rel,← forget X,hh e he,av_congr hh]

theorem dual_second (P : Params r s d) (sub : (d:ℝ) < critical r s) :
    Tendsto (fun m => let S := families (m*(r+s)/d) m d (r+s); av S (fun E => (rel r S E)^2))
      (orders r (r+s) d) (𝓝 (Statement.ratioConstant d (r+s) (start d))) := by
  refine on_orders P (fun n m => av (families n m d (r+s))
    (fun E => rel r (families n m d (r+s)) E ^ 2)) ?_
  refine (retained_second P sub).congr fun X => ?_
  rw [← forget X]
  exact av_congr fun e he => congrArg (· ^2) ((observed_eq X e).symm.trans (always r X he))

end
end Occupy.Dual
