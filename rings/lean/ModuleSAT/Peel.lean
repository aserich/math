module
public import ModuleSAT.Connected

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {p : Dist (G →+ F)} {q : Dist F} {N k n m h l j : ℕ} [NeZero N]
  {χ : F →+ ZMod N} {d e : G →+ ZMod N} {y z u : ZMod N}
  {a : Mark G F k} {b : F} {D : Fin k → G →+ ZMod N}
  {W : Fin k → ZMod N} {M : Fin k → ℕ} {i : Fin k}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}

omit [Fintype F] [Fintype G]

def own (B : Instance G F k n m) (S : Finset (Fin m)) (e : Fin m) :=
  ends B e \ verts B (S.erase e)

theorem twice (B : Instance G F k n m) (S : Finset (Fin m)) :
    2 * (verts B S).card ≤ ∑ e ∈ S, ((ends B e).card + (own B S e).card) := by
  let V := verts B S
  let f (v : Fin n) (e : Fin m) :=
    (if v ∈ ends B e then 1 else 0) + (if v ∈ own B S e then 1 else 0)
  have he (v) (hv : v ∈ V) : 2 ≤ ∑ e ∈ S, f v e := by
    obtain ⟨e,he,hi⟩ := mem_biUnion.mp hv
    unfold f
    rw [sum_add_distrib,← card_filter,← card_filter]
    by_cases h : v ∈ verts B (S.erase e)
    · obtain ⟨r,hr,hv⟩ := mem_biUnion.mp h
      have hh : 1 < #(S.filter fun r => v ∈ ends B r) := one_lt_card.mpr
        ⟨r,mem_filter.mpr ⟨(mem_erase.mp hr).2,hv⟩,e,mem_filter.mpr ⟨he,hi⟩,(mem_erase.mp hr).1⟩
      exact le_add_right hh
    have hu := card_pos.mpr (show (S.filter fun r => v ∈ ends B r).Nonempty from
       ⟨e,mem_filter.mpr ⟨he,hi⟩⟩)
    have ht := card_pos.mpr (show (S.filter fun r => v ∈ own B S r).Nonempty from
       ⟨e,mem_filter.mpr ⟨he,mem_sdiff.mpr ⟨hi,h⟩⟩⟩)
    omega
  have hh := sum_le_sum he
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_comm] at hh
  refine hh.trans (sum_le_sum fun r _ => ?_)
  unfold f
  rw [sum_add_distrib,← card_filter,← card_filter]
  exact Nat.add_le_add (card_le_card fun _ h => (mem_filter.mp h).2)
    (card_le_card fun _ h => (mem_filter.mp h).2)

def terminal (B : Instance G F k n m) (S : Finset (Fin m)) (r : Fin m) (i : Fin k) :=
  ∀ j, j ≠ i → slots B r j ∉ verts B (S.erase r)

theorem forest.terminal (hf : forest B S) (hk : 2 ≤ k) (hs : S.Nonempty) :
    ∃ r ∈ S, ∃ i, ModuleSAT.terminal B S r i := by
  have hex : ∃ r ∈ S, #(ends B r ∩ verts B (S.erase r)) ≤ 1 := by
    by_contra! hh
    have hu (e) (he : e ∈ S) : (ends B e).card + (own B S e).card ≤ 2*(k-1) := by
      unfold own
      have := card_sdiff_add_card_inter (ends B e) (verts B (S.erase e))
      have := hh e he
      have := ends_bound B e
      omega
    have hl := (twice B S).trans (sum_le_card_nsmul S _ _ hu)
    rw [smul_eq_mul,Nat.mul_comm S.card, mul_assoc] at hl
    have ht := hf S (Subset.refl _) hs
    unfold treeSize at ht
    omega
  obtain ⟨r,hr,he⟩ := hex
  refine ⟨r,hr,?_⟩
  by_cases h : ∃ i, slots B r i ∈ verts B (S.erase r)
  · obtain ⟨i,hi⟩ := h
    exact ⟨i,fun j hj h => hj (hf.injective hr (card_le_one_iff.mp he
      (mem_inter.mpr ⟨mem_ends.mpr ⟨j,rfl⟩,h⟩) (mem_inter.mpr ⟨mem_ends.mpr ⟨i,rfl⟩,hi⟩)))⟩
  exact ⟨⟨0,by omega⟩,fun j _ hj => h ⟨j,hj⟩⟩

end
end ModuleSAT

