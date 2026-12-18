module
public import UE.EnoughEdges

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section

open scoped Classical
variable {A M V D : Type} [Fintype A] [Fintype M] [Fintype V] [Fintype D]
  {k n m l j q : ℕ} {a b c t r p s ε δ : ℝ} {W : Rules A M k}
variable [DecidableEq A] [DecidableEq V]

variable [NeZero q]

theorem edge_capacity : Fintype.card (Slice (Fin n) k) = n.choose k := by
  rw [Fintype.card_finset_len,Fintype.card_fin]

theorem simple_low (q : ℕ) [NeZero q] (hk : 3 ≤ k)
    {z : ℝ} (hz : 0 < z) (he : truncMean z = k)
    (h0 : 0 ≤ a) (ha : a < density k z)
    (l : ℕ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ a*n →
      m ≤ n.choose k ∧ simpleMean (q := q) (lowerEvent n m l ε) m k ≤ δ := by
  filter_upwards [inspect_low (entire q k) hk hz he h0 ha l hε (half_pos hδ),many_edges hk a]
    with n hn hv
  intro m hm
  obtain ⟨hl,hh⟩ := hv.2 hm
  have hk' : k ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hf := hn m hm True
  rw [finite_event _ _ hk',style,ite_eq_left trivial] at hf
  exact ⟨hl,simple_transfer (by simpa) (by rwa [edge_capacity]) (by rwa [edge_capacity]) _ hf⟩

theorem simple_high (hq : 2 ≤ q) (hk : 3 ≤ k)
    {z : ℝ} (hz : 0 < z) (he : truncMean z = k)
    (ha : density k z < a) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a*n ≤ (m:ℝ) → m ≤ n.choose k →
      simpleMean (fun D : Finset (Fin n → Fin q) => D.Nonempty) m k ≤ δ := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have h0 := (density_pos (by omega) hz).trans hb
  filter_upwards [unsolvable (entire q k) hk hz he hb (no_constant hq k) (half_pos hδ),
    many_edges hk a, (atRate_law (h0.trans hb').le).lower hb'] with n hn hv ha'
  intro m hm hm'
  have hk' : k ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hl := atRate_le (h0.trans hb').le n
  obtain ⟨hw,hh⟩ := hv.2 hl
  have hle : atRate a n ≤ m := by exact_mod_cast hl.trans hm
  refine le_trans (simple_anti _ (fun _ _ h hu => hu.mono h) hle (by rwa [edge_capacity])) ?_
  refine simple_transfer (by simpa) (by rwa [edge_capacity]) (by rwa [edge_capacity]) _ ?_
  refine (chance_mono _ ?_).trans (hn (Fintype.card_fin n) ha' .distinct)
  rintro X ⟨z,hz'⟩
  exact ⟨z,(mem_filter.mp hz').2⟩

end
end UE

