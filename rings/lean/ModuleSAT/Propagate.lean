module
public import ModuleSAT.Strict

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}

/-- Close under passing from a value of one supported map at x to the
    value of any other supported map at the very same x. -/
def spreadOnce (p : Dist (G →+ F)) (H : AddSubgroup F) : AddSubgroup F :=
  H ⊔ ⨆ α, ⨆ (_ : 0 < p α), ⨆ β, ⨆ (_ : 0 < p β), (H.comap α).map β

def rounds (p : Dist (G →+ F)) (H : AddSubgroup F) : ℕ → AddSubgroup F
  | 0 => H
  | n+1 => spreadOnce p (rounds p H n)

def hull (p : Dist (G →+ F)) (H : AddSubgroup F) :=
  rounds p H (Nat.log 2 (Nat.card F))

theorem propagate_pair (h : spreadOnce p H ≤ H) : ∃ K, Pairing p K H := by
  obtain ⟨α,hα⟩ := p.positive
  have hh (β γ : G →+ F) (hb : 0 < p β) (hc : 0 < p γ) : H.comap β ≤ H.comap γ := by
    rw [← AddSubgroup.map_le_iff_le_comap]
    refine le_trans ?_ h
    exact le_trans (le_iSup_of_le β (le_iSup_of_le hb
      (le_iSup_of_le γ (le_iSup (fun _ : 0 < p γ => (H.comap β).map γ) hc)))) le_sup_right
  exact ⟨H.comap α,fun β hb => le_antisymm (hh β α hb hα) (hh α β hα hb)⟩

theorem rounds_le (hh : H ≤ J) (he : Pairing p K J) (n : ℕ) : rounds p H n ≤ J := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    refine sup_le ih (iSup_le fun α => iSup_le fun hα => iSup_le fun β =>
      iSup_le fun hβ => AddSubgroup.map_le_iff_le_comap.mpr ?_)
    rw [he β hβ,← he α hα]
    exact AddSubgroup.comap_mono ih

theorem hull_min (hh : H ≤ J) (he : Pairing p K J) : hull p H ≤ J :=
  rounds_le hh he _

theorem hull_contains (p : Dist (G →+ F)) (H : AddSubgroup F) : H ≤ hull p H := by
  suffices hh : ∀ n, H ≤ rounds p H n from hh _
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans le_sup_left

theorem rounds_bound (h : ¬rounds p H (n+1) ≤ rounds p H n) :
    (n+1:ℝ) * log 2 ≤ hsize (rounds p H (n+1)) := by
  induction n with
  | zero =>
    have he := hsize_gap (lt_of_le_not_ge (show rounds p H 0 ≤ rounds p H 1 from
      le_sup_left) h)
    simp only [Nat.cast_zero,zero_add,one_mul]
    linarith [hsize_nonneg (rounds p H 0)]
  | succ n ih =>
    have hn : ¬rounds p H (n+1) ≤ rounds p H n := by
      intro he
      have hh := le_antisymm he le_sup_left
      exact h (show spreadOnce p (rounds p H (n+1)) ≤ rounds p H (n+1) by
        conv_lhs => rw [hh]
        exact le_rfl)
    have he := hsize_gap (lt_of_le_not_ge
      (show rounds p H (n+1) ≤ rounds p H (n+1+1) from le_sup_left) h)
    rw [Nat.cast_succ]
    linarith [ih hn]

theorem hull_pair (p : Dist (G →+ F)) (H : AddSubgroup F) :
    ∃ K, Pairing p K (hull p H) := by
  apply propagate_pair
  let d := Nat.log 2 (Nat.card F)
  change rounds p H (d+1) ≤ rounds p H d
  by_contra hn
  have he := (rounds_bound hn).trans (hsize_mono le_top)
  rw [hsize_top] at he
  have hm := Real.log_lt_log (show (0:ℝ) < Nat.card F by exact_mod_cast Nat.card_pos)
    (show (Nat.card F:ℝ) < (2:ℝ)^(d+1) by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.card F))
  rw [Real.log_pow,Nat.cast_succ] at hm
  exact hm.not_ge he

theorem hull_bot (p : Dist (G →+ F)) : hull p ⊥ = remnant p := by
  obtain ⟨K,hK⟩ := remnant_pair p
  obtain ⟨L,hL⟩ := hull_pair p ⊥
  exact le_antisymm (hull_min bot_le hK) (remnant_le hL)

end
end ModuleSAT

