module
public import ModuleSAT.Reflects
public import ModuleSAT.ExtremalStatement

@[expose] public section
namespace ModuleSAT
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {p : Dist (G →+ F)} {q : Dist F} {H J : AddSubgroup F} {k : ℕ} {t : ℝ}

/-- The lower estimate for the common-preimage closure requires no surjectivity.
    The doubled character group in Injection supplies the comparison. -/
theorem nononto_bound (p : Dist (G →+ F)) (H : AddSubgroup F) (hk : 2 ≤ k) (ht : 0 ≤ t) :
    cost H (hull p ⊥) * xorLoss k t ≤ pressure (iid p k) H t := by
  obtain ⟨K,hK⟩ := hull_pair p ⊥
  exact projection_lower _ K _ _ (fun _ => hull p ⊥)
    (fun a ha i => hK _ (iid_positive.mp ha i)) (fun _ _ => rfl) hk ht

/-- On attainable targets disjoint from the closure, the deficit is exactly
    the binary curve times the log size at *every* density. -/
theorem disjoint_loss (hJ : Attainable p J) (hd : J ⊓ hull p ⊥ = ⊥)
    (hk : 2 ≤ k) (ht : 0 ≤ t) :
    pressure (iid p k) J t = hsize J * xorLoss k t := by
  obtain ⟨_,hK⟩ := hJ
  refine le_antisymm ((hK.shared k).bound hk ht le_rfl) ?_
  simpa only [cost,hd,hsize_bot,sub_zero] using nononto_bound p J hk ht

theorem delayed_target (hc : ∀ z, targets p q k z ≠ ⊥) (hk : 3 ≤ k)
    (h : xorThreshold k < critical p q k) :
    ∃ z J, Attainable p J ∧ targets p q k z ≤ J ⊓ hull p ⊥ := by
  have hk' : 2 ≤ k := by omega
  have ht := (xor_positive hk').trans h
  obtain ⟨_,z,hz⟩ := critical_mem hc
  obtain ⟨J,hJ,hH⟩ := pressure_needs_common hk ht hz
  refine ⟨z,J,hJ,le_inf hH ?_⟩
  by_contra hn
  exact (mul_pos (log_two.trans_le (cost_ge hn)) (xor_above hk' h)).not_ge
    ((nononto_bound p _ hk' ht.le).trans_eq hz)

theorem disjoint_test (hc : ∀ z, targets p q k z ≠ ⊥) (hk : 3 ≤ k)
    (hl : linearCase p q k) (hd : ∀ J, Attainable p J → J ⊓ hull p ⊥ = ⊥) :
    critical p q k = xorThreshold k := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (critical_floor hc hl (by omega))
  obtain ⟨z,J,hJ,hz⟩ := delayed_target hc hk h
  exact hc z (le_bot_iff.mp (hz.trans_eq (hd J hJ)))

end
end ModuleSAT
