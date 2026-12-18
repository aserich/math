module
public import OnePool.Tangent

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {S Q Y : Type} {k n N : ℕ} {a b c ε δ h : ℝ}
  {tag : Fin k → Y} {A : Sheet Q k n} {D : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k}

/-- Exactly the rows outside I stay empty. The rows in P ⊆ I
    have been converted to tests. -/
def mixed (D : Fin k → Rate Q) (I P : Finset (Fin n)) : Sheet Q k n :=
  fun i => if i ∈ P then Row.tests D else cold Q k I i

theorem legal_mix (hb : 1 ≤ b) (hd : ∀ i, Block (D i) b)
    (I P : Finset (Fin n)) : Legal (mixed D I P) b := by
  intro i
  rw [mixed]
  split
  · exact hd
  exact legal_cold I hb i

theorem outside {I P : Finset (Fin n)} (hp : P ⊆ I) :
    free (mixed D I P) = Iᶜ := by
  ext i
  by_cases hi : i ∈ P
  · simp [mixed,hi,hp hi]
  simp [mixed,hi,cold]

variable [Fintype Q] [DecidableEq Y] [Nonempty S] [NeZero n]

theorem sweep (l : Ready M tag b) (hd : ∀ i, Block (D i) b)
    (ht : SupportsAt M tag D a) (ha : Accurate M tag n N 1 b δ ε)
    (I : Finset (Fin n)) (hi : δ*n ≤ Iᶜ.card) (P : Finset (Fin n)) (hp : P ⊆ I) :
    pinTotal M tag (mixed D I P) N ≤
      pinTotal M tag (cold Q k I) N + P.card * (a + 2*ε) := by
  induction P using Finset.induction_on with
  | empty => simp [show mixed D I ∅ = cold Q k I by ext; simp [mixed]]
  | @insert r P hr ih =>
    have hp' : P ⊆ I := (subset_insert r P).trans hp
    have hu : r ∈ I := hp (mem_insert_self _ _)
    let A := Function.update (mixed D I P) r Row.empty
    have hv : Legal A b := (legal_mix l.ge hd I P).replace r (Row.legal_empty l.ge)
    have hf : r ∈ free A := by simp [A]
    have hs : δ*n ≤ (free A).card := by
      refine hi.trans (Nat.cast_le.mpr (card_le_card ?_))
      rw [← outside (D := D) hp']
      intro j hj
      by_cases e : j = r
      · exact e.symm ▸ hf
      simpa only [A,mem_free,Function.update_of_ne e] using hj
    have hx : Function.update A r .live = mixed D I P := by
      funext i
      by_cases h : i = r
      · simp [h,mixed,hr,cold,hu]
      simp [A,h]
    have hy : Function.update A r (.tests D) = mixed D I (insert r P) := by
      funext i
      by_cases h : i = r
      · simp [h,mixed]
      simp [A,h,mixed]
    have h := swap l hd ht ha hv hs hf
    rw [hx,hy] at h
    rw [card_insert_of_notMem hr,Nat.cast_succ]
    linarith [ih hp']


end
end OnePool
