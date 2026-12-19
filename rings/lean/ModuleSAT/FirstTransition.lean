module
public import ModuleSAT.Remnant
public import ModuleSAT.Statement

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

theorem Shared.sure (hw : Shared w K J) (hk : 3 ≤ k) (h : Density M t)
    (ht : t < xorThreshold k) :
    Vanishes (fun n => chance (experiment w (n+1) (M n)) (lacking J)) := by
  have hk' : 2 ≤ k := by omega
  exact hw.release hk h ht (hw.zero hk' (xor_positive hk').le le_rfl (xor_first hk'))

theorem FullMaps.sure (hw : FullMaps w) (hk : 3 ≤ k) (h : Density M t)
    (ht : t < xorThreshold k) :
    Vanishes (fun n => chance (experiment w (n+1) (M n)) (lacking ⊤)) :=
  Shared.sure (K := ⊤) hw hk h ht

theorem no_cover (h : Density M t) (hp : 0 < pressure w H t) :
    Vanishes (fun n => chance (experiment w (n+1) (M n))
      (fun Z => box (Fin (M n)) H ≤ (mat Z).range)) := by
  apply gate_zero w h (φ := fun n Z => mask (box (Fin (M n)) H ≤ (mat Z).range))
    (fun _ _ => mask_nn _)
  apply (deficit_tail w H h hp).bound
  refine Eventually.of_forall fun _ => ?_
  rw [abs_of_nonneg (Dist.nonneg _ (fun _ => mask_nn _))]
  exact chance_mono _ fun Z hz => by rw [(deficit_zero _ _).mpr hz,zero_div]

theorem FullMaps.above (hw : FullMaps w) (hk : 2 ≤ k) (h : Density M t)
    (ht : xorThreshold k < t) (hK : Component w K) (hn : K ≠ ⊤) :
    Vanishes (fun n => chance (experiment w (n+1) (M n))
      (fun Z => box (Fin (M n)) ⊤ ≤ (mat Z).range)) := by
  apply no_cover h
  rw [pressure_top _ h.nonneg]
  exact (mul_pos (log_two.trans_le (cost_ge (mt top_le_iff.mp hn)))
    (xor_above hk ht)).trans_le (hK.lower hw hk h.nonneg)

theorem FullMaps.onset (hw : FullMaps w) (hk : 3 ≤ k) :
    (∀ s > xorThreshold k, 0 < rankLoss w s) ↔ ∃ K ≠ ⊤, Component w K := by
  constructor
  · intro h
    exact (hw.alternative hk).resolve_right (by rintro ⟨s,hs,hh⟩;exact (h s hs).ne hh.symm)
  rintro ⟨K,hK,he⟩ s hs
  have hk' : 2 ≤ k := by omega
  exact (mul_pos (log_two.trans_le (cost_ge (mt top_le_iff.mp hK)))
    (xor_above hk' hs)).trans_le (he.lower hw hk' ((xor_positive hk').trans hs).le)

theorem first_branch (hp : AllOnto p) (hk : 3 ≤ k) :
    ∃ s > xorThreshold k, ∀ t ∈ Set.Icc (0:ℝ) s,
      rankLoss (iid p k) t = cost ⊤ (remnant p) * xorLoss k t := by
  obtain ⟨K,hK⟩ := remnant_pair p
  obtain ⟨s,hs,he⟩ := remnant_delay hp hk
  refine ⟨s,hs,fun t ht => ?_⟩
  have hz := le_antisymm ((pressure_mono _ _ ht.1 ht.2).trans_eq he)
    (pressure_nn _ _ ht.1)
  rw [pressure_eq,hK.project hp (by omega) ht.1,quotient_size] at hz
  rw [cost,top_inf_eq,hsize_top]
  exact sub_eq_zero.mp hz

end
end ModuleSAT

