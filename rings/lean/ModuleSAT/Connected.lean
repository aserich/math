module
public import ModuleSAT.Forest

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

theorem minimal_subsystem (h : ¬solvable B S) :
    ∃ T ⊆ S, minimal B T := by
  classical
  let trials := S.powerset.filter (fun T => ¬solvable B T)
  obtain ⟨T,ht,hu⟩ := exists_min_image trials card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  have hh := mem_filter.mp ht
  have hts := mem_powerset.mp hh.1
  refine ⟨T,hts,hh.2,fun R hr => ?_⟩
  by_contra hn
  exact (card_lt_card hr).not_ge (hu _ (mem_filter.mpr
    ⟨mem_powerset.mpr (hr.1.trans hts),hn⟩))

theorem minimal.crossing (h : minimal B S) (ht : T ⊂ S) (he : T.Nonempty) :
    ∃ r ∈ S, r ∉ T ∧ (ends B r ∩ verts B T).Nonempty := by
  by_contra! hh
  have hv : S \ T ⊂ S := by
    refine ⟨sdiff_subset,fun hg => ?_⟩
    obtain ⟨r,hr⟩ := he
    exact (mem_sdiff.mp (hg (ht.1 hr))).2 hr
  obtain ⟨x,hx⟩ := h.2 _ ht
  obtain ⟨y,hy⟩ := h.2 _ hv
  let w : Fin n → G := fun i => if i ∈ verts B T then x i else y i
  have hx' := solve_local (y := w) hx (fun i hi => ite_eq_left hi)
  have hy' : solves w B (S \ T) := by
    apply solve_local hy
    intro i hi
    apply ite_eq_right
    intro hu
    obtain ⟨r,hr,j,hj⟩ := mem_verts.mp hi
    exact (show (ends B r ∩ verts B T).Nonempty from
      ⟨i,mem_inter.mpr ⟨mem_ends.mpr ⟨j,hj⟩,hu⟩⟩).ne_empty (hh r (mem_sdiff.mp hr).1 (mem_sdiff.mp hr).2)
  apply h.1
  refine ⟨w,fun r hr => ?_⟩
  by_cases hs : r ∈ T
  · exact hx' _ hs
  exact hy' _ (mem_sdiff.mpr ⟨hr,hs⟩)

theorem minimal.extract (h : minimal B S) (hj : j ≤ S.card) :
    ∃ T ⊆ S, T.card = j ∧ (verts B T).card ≤ treeSize k j := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ j ih =>
    by_cases hj' : j = 0
    · obtain ⟨r,hr⟩ := h.ne
      refine ⟨{r},singleton_subset_iff.mpr hr,by simp [hj'],?_⟩
      rw [verts_singleton,hj',treeSize,Nat.mul_one]
      exact (ends_bound B r).trans (by omega)
    obtain ⟨T,hT,ht,hv⟩ := ih (by omega)
    have hh : T ⊂ S := ⟨hT,fun hn => by have := card_le_card hn;omega⟩
    obtain ⟨r,hr,hn,hv'⟩ := h.crossing hh (card_pos.mp (by omega))
    refine ⟨insert r T,insert_subset hr hT,by rw [card_insert_of_notMem hn,ht],?_⟩
    rw [verts,biUnion_insert]
    have hc := card_union_add_card_inter (ends B r) (verts B T)
    have hi := card_pos.mpr hv'
    have hb := ends_bound B r
    unfold verts treeSize at *
    rw [Nat.mul_succ]
    omega

theorem minimal.size (h : minimal B S) : (verts B S).card ≤ treeSize k S.card := by
  obtain ⟨T,hT,ht,he⟩ := h.extract (le_refl _)
  rwa [eq_of_subset_of_card_le hT ht.ge] at he

theorem minimal.eq_size (h : minimal B S) (hf : forest B S) :
    (verts B S).card = treeSize k S.card :=
  le_antisymm h.size (hf _ (Subset.refl _) h.ne)

end
end ModuleSAT

