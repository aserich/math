module
public import ModuleSAT.Pools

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
  {P : Fin k → Finset (Fin m)} {V : Fin k → Finset (Fin n)}
  {Z : Finset (Fin n)} {w : Fin k → Fin n} {B' : Fin k → Instance G F k n m}

section
omit [Fintype F] [Fintype G]

theorem join_forest (hk : 1 ≤ k) (hp : Pools (S.erase r) P) (hv : Pools Z V)
    (hs : ∀ j, slots B r j ∈ V j)
    (hl : ∀ j, verts B (P j) ⊆ V j) (hf : ∀ j, forest B (P j)) :
    forest B S := by
  intro T ht hn
  have he : T ∩ S.erase r = T.erase r := by
    ext a
    simp only [mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,ht h.2⟩⟩
  have hc := hp.count T
  rw [he] at hc
  have hm (j) (hj : (T ∩ P j).Nonempty) :
      treeSize k (T ∩ P j).card ≤ (verts B T ∩ V j).card :=
    (hf j _ inter_subset_right hj).trans (card_le_card (subset_inter
      (verts_mono B inter_subset_left) ((verts_mono B inter_subset_right).trans (hl j))))
  have hh : (∑ j, (verts B T ∩ V j).card) ≤ (verts B T).card := by
    rw [← hv.count]
    exact card_le_card inter_subset_left
  apply le_trans _ hh
  by_cases hr : r ∈ T
  · rw [← card_erase_add_one hr,hc,tree_sum hk]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : (T ∩ P j).Nonempty
    · exact hm j hj
    rw [not_nonempty_iff_eq_empty.mp hj,card_empty,treeSize,Nat.mul_zero,zero_add]
    exact card_pos.mpr ⟨_,mem_inter.mpr ⟨slot_end B hr j,hs j⟩⟩
  rw [erase_eq_of_notMem hr] at hc
  rw [treeSize,hc,mul_sum]
  apply Nat.succ_le_of_lt
  apply sum_lt_sum
  · intro j _
    by_cases hj : (T ∩ P j).Nonempty
    · exact (Nat.le_succ _).trans (hm j hj)
    simp [not_nonempty_iff_eq_empty.mp hj]
  obtain ⟨s,hst⟩ := hn
  obtain ⟨j,hj⟩ := (hp.mem s).mp (mem_erase.mpr ⟨fun h => hr (h ▸ hst),ht hst⟩)
  exact ⟨j,mem_univ _,hm j ⟨s,mem_inter.mpr ⟨hst,hj⟩⟩⟩

omit [NeZero N] in
theorem join_forces {x : Fin n → G} (hi : ∀ j, j ≠ i → D j + χ.comp (a j) = 0)
    (hx : ∀ j, D j (x (w j)) = W j) (hb : satisfies x ((a,w),b)) :
    (D i + χ.comp (a i)) (x (w i)) = (∑ j, W j) + χ b := by
  change ∑ j, a j (x (w j)) = b at hb
  rw [← hb,map_sum,← sum_add_distrib,Fintype.sum_eq_single i]
  · rw [← hx]
    rfl
  intro j hj
  rw [← hx]
  exact DFunLike.congr_fun (hi j hj) (x (w j))
end

end
end ModuleSAT

