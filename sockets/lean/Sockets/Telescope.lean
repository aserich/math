module
public import Sockets.Steps

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k N : ℕ} {a b C t δ ε : ℝ} {I : Finset (Fin n)}
  {tag : Fin k → Y} {i j : Fin k} {r : Fin n} {ρ : Pattern k}
  {e : Design n tag} {v : Design (n+1) tag}

variable {Bf : Buffers I k}

variable [Fintype S] [Fintype Q] [DecidableEq Y] [Nonempty S] [NeZero n]
  {M : Model S Q k} {Ψ : Tests Q k} {α₀ : ℝ} [NeZero N]

variable {h c : ℝ} {U : (Fin k → Trial Q) → Dist S → ℝ}

variable {η θ α γ : ℝ} {D m L : ℕ}

variable [NeZero m] [NeZero L]

omit [NeZero n] [Fintype Q] in
theorem Ready.telescoping (l : Ready M tag b) (hm : k+D ≤ m) (hmL : m ≤ L)
    (hN : N ≤ m) (hd : 0 ≤ δ) (hg : 0 ≤ η) (hD : δ*L ≤ (D:ℝ)) (hD' : (D:ℝ) ≤ η*m)
    (hr : ∀ n : ℕ, ∀ [NeZero n], m ≤ n → n < L → GrowthStep M tag n N δ η c) :
    totalGain M tag (full Q k L) ≤ m*(6*roof k b) + ((L:ℝ)-m)*c + D*(2*roof k b) := by
  have hh (n : ℕ) (hn : m ≤ n) (hn' : n ≤ L) : ∀ [NeZero n], ∃ I : Finset (Fin n),
      Iᶜ.card = D ∧ pinTotal M tag (cold Q k I) N ≤ m*(6*roof k b) + ((n:ℝ)-m)*c := by
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨I,hI⟩ := reserve (by omega : D ≤ m)
      refine ⟨I,hI,?_⟩
      rw [sub_self,zero_mul,add_zero]
      exact l.pinned_growth (legal_cold _ l.ge) hN
    | succ n hn ih =>
      intro _
      have hn₀ : NeZero n := NeZero.of_pos ((Nat.pos_of_ne_zero (NeZero.ne m)).trans_le hn)
      obtain ⟨I,hI,hx⟩ := ih (by omega)
      have hi : k ≤ I.card := by
        rw [card_compl,Fintype.card_fin] at hI
        omega
      have hw : δ*n ≤ Iᶜ.card := hI.symm ▸ ((mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (by omega : n ≤ L)) hd).trans hD)
      have hz : (Iᶜ.card:ℝ) ≤ η*n := hI.symm ▸ (hD'.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hg))
      have hu := hr n hn (by omega) I hi hw hz
      refine ⟨grown I,(grown_idle I).trans hI,?_⟩
      rw [Nat.cast_succ]
      linarith
  obtain ⟨I,hI,hx⟩ := hh L hmL le_rfl
  have hc := l.full_le I
  rw [hI] at hc
  exact hc.trans (add_le_add (le_trans (l.total_pin (legal_cold I l.ge) N) hx) le_rfl)

end
end Sockets

