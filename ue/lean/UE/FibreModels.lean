module
public import UE.FibreSimple
public import Diagonal.Statement

@[expose] public section
namespace UE.Fibre
open Real Finset Filter Topology
open scoped Classical
noncomputable section
variable {k m n : ℕ} {p ε δ z y : ℝ} {L : ℕ → ℕ}
  {V A M : Type} [Fintype V] [DecidableEq V] [Fintype M] [Fintype A]
variable [Nonempty A] [DecidableEq A]

omit [Nonempty A] [Fintype A] in
theorem observed_fin (D : Finset (Fin n → A)) :
    observed D = Statement.diagonalFrequency D := by
  simp only [observed,Statement.diagonalFrequency,Fintype.card_fin]

/-- Joint success read from the canonical set and the list of solutions. -/
def ResultOn (W : Rules A M k) (p ε : ℝ) (B : Finset V) (D : Finset (V → A)) :=
  D.Nonempty ∧ |B.card / (Fintype.card V:ℝ)-p| ≤ ε ∧
  (∀ z ∈ D, closeTo W ε B z) ∧
  (∀ (s : ℝ) (S : Finset V), (∀ z ∈ D, closeTo W s S z) →
    ((S \ B).card:ℝ) ≤
      ((Fintype.card A:ℝ)/(Fintype.card A-1)*s + ε)*Fintype.card V ∧
    (S.card:ℝ) ≤ (p+(Fintype.card A:ℝ)/(Fintype.card A-1)*s + ε)*Fintype.card V) ∧
  (∃ S : Finset V, p * Fintype.card V ≤ (S.card:ℝ) ∧
    ∀ z ∈ D, closeTo W ε S z) ∧
  |observed D - 1/(Fintype.card A:ℝ) - (1-1/(Fintype.card A:ℝ))*p^2| ≤ ε

theorem read_result [Nonempty V] (W : Rules A M k) (p ε : ℝ) (X : Sample V M m k) :
    ResultOn W p ε (backbone X.1) (pool W X) ↔ Result W p ε X := by
  have hn : (pool W X).Nonempty ↔ 0 < found W X := by rw [pool_size,Nat.cast_pos,card_pos]
  by_cases hz : 0 < found W X
  · rw [ResultOn,Result,hn,observed_eq hz,fraction_def]
    simp only [pool,mem_filter,mem_univ,true_and,rigid]
  simp only [ResultOn,Result,hn,hz,false_and]

/-- In a uniform simple graph, use independent uniform slot orders. When
    the marks induce a permutation-invariant law, any graph-dependent
    choice of slot orders gives the same bound. -/
def Simple (W : Rules A M k) (V : Type) [Fintype V] [DecidableEq V]
    (m : ℕ) (p ε δ : ℝ) :=
  let H : Finset V → Finset (V → A) → Prop := fun B D => ¬ResultOn W p ε B D
  m ≤ (Fintype.card V).choose k ∧ randomMean W H m ≤ δ ∧
  (Partial.Invariant (Partial.forget W) →
    ∀ g : Graph V m k → Fin m → Equiv.Perm (Fin k), chosenMean W H g ≤ δ)

theorem simple_limit (W : Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate L (density k y)) (hc : ∃ a, W.common a) (hq : 2 ≤ Fintype.card A)
    (hf : Coverage k L (survival y)) (heps : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → Simple W V (L n) (survival y) ε δ := by
  filter_upwards [limit W hk hz he hy hm hc hq hf heps (half_pos hd),
    many_edges hk (density k y + 1),hm.upper (show density k y < density k y + 1 by linarith)]
    with n h hn hl
  intro V _ _ _ hv
  obtain ⟨hm1,hm2⟩ := hn.2 hl
  have hcard : Fintype.card (Slice V k) = n.choose k := by rw [Fintype.card_finset_len,hv]
  let H : Finset V → Finset (V → A) → Prop := fun B D => ¬ResultOn W (survival y) ε B D
  have hp : randomMean W H (L n) ≤ δ := by
    apply graph_transfer W H (by omega) (by rwa [hcard]) (by rwa [hcard])
    simp only [H,read_result]
    exact h hv .distinct
  exact ⟨by rwa [hv],hp,fun hi g => (any_orientation W H hi g).trans_le hp⟩

theorem all_models (W : Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate L (density k y)) (hc : ∃ a, W.common a) (hq : 2 ≤ Fintype.card A)
    (hf : Coverage k L (survival y)) (heps : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n →
      (∀ mode, chance (law W mode V (L n)) (fun X => ¬Result W (survival y) ε X) ≤ δ) ∧
      Simple W V (L n) (survival y) ε δ := by
  filter_upwards [limit W hk hz he hy hm hc hq hf heps hd,
    simple_limit W hk hz he hy hm hc hq hf heps hd] with n h g
  intro V _ _ _ hv
  exact ⟨h hv,g hv⟩

end
end UE.Fibre
