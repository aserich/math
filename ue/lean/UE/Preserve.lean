module
public import UE.Reading

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}
variable {d : Market k} {g : Switch m k} {i : ℕ}

namespace Respects

omit [Fintype V] in
theorem wire (h : Respects (d.record x) g) (ht : i < d.T) (j : Link m k) :
    d.bid x i (flat x (g j)) = d.bid x i (flat x j) ∧
    (d.chosen x i (g j).1 = (g j).2 ↔ d.chosen x i j.1 = j.2) := by
  have he := congrFun (h j) ⟨i,ht⟩
  exact ⟨congrArg (fun z => z.1.val) he, by
    simpa [Market.record] using congrArg Prod.snd he⟩

omit [Fintype V] in
theorem choice (h : Respects (d.record x) g) (ht : i < d.T)
    (hu : d.bid (shuffle x g) i = d.bid x i) :
    d.chosen (shuffle x g) i = d.chosen x i := by
  funext e
  rw [Market.chosen,hu]
  exact congrArg d.pick (funext fun j => (h.wire ht (e,j)).1)

omit [Fintype V] in
theorem ballots (h : Respects (d.record x) g) (ht : i < d.T)
    (hu : d.bid (shuffle x g) i = d.bid x i) (v) :
    d.votes (shuffle x g) v i = d.votes x v i := by
  rw [Market.votes_wire,Market.votes_wire,h.choice ht hu]
  apply Fintype.sum_equiv g
  intro j
  rw [(h.wire ht j).2]
  rfl

omit [Fintype V] in
theorem prices (h : Respects (d.record x) g) (ht : i ≤ d.T) :
    d.bid (shuffle x g) i = d.bid x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hu := ih (le_trans (Nat.le_succ _) ht)
    funext v
    rw [Market.bid_succ,Market.bid_succ,h.ballots ht hu,hu]

omit [Fintype V] in
theorem invariant (h : Respects (d.record x) g) :
    d.record (shuffle x g) = d.record x := by
  funext j t
  have hu := h.prices t.isLt.le
  apply Prod.ext
  · apply Subtype.ext
    change d.bid (shuffle x g) t (flat x (g j)) = _
    rw [hu]
    exact (h.wire t.isLt j).1
  simp only [Market.record,h.choice t.isLt hu]

theorem paid (h : Respects (d.record x) g) :
    d.bill (shuffle x g) = d.bill x := by
  unfold Market.bill Market.meanLoad
  refine sum_congr rfl fun v _ => ?_
  have he : ∑ i ∈ range d.T, d.votes (shuffle x g) v i =
      ∑ i ∈ range d.T, d.votes x v i := by
    refine sum_congr rfl fun i hi => ?_
    have ht := mem_range.mp hi
    exact h.ballots ht (h.prices ht.le) v
  rw [he]

theorem internal (h : Respects (d.record x) g) (ht : i < d.T)
    (r : ℝ) (e : Fin m) (j : Fin k) :
    shuffle x g e j ∈ level (d.bid x i) r ↔ x e j ∈ level (d.bid x i) r := by
  rw [level_mem,level_mem]
  exact iff_of_eq (congrArg (r ≤ ·) (h.wire ht (e,j)).1)

end Respects

end
end UE

